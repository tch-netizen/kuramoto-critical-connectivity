import GaugeQuarticWindow
import GaugeQuarticTint

namespace KuramotoCore.Round12.Quartic.Gauge

variable {n : ℕ}

theorem key_power (hn : 0<n) (G : Graph n) {θ : Phase n} (ha : Aligned θ) (i j : ℤ) :
    value G θ (key false i (-i) j (-j))=power θ i*power θ j := by
  have hr (k : ℤ) (x y : ℤ) := mark_value hn G ha (.square k) (false,0,0,x,y)
  have he (k : ℤ) (x y : ℤ) :
      value G θ (false,2*k,2*(-k),x,y)=power θ k*value G θ (false,0,0,x,y) := by
    simpa only [mark,Atom.amount,neg_mul,mul_neg] using hr k x y
  rw [key,he,pair_exchange,he,value_const hn]
  ring

theorem key_power_single (hn : 0<n) (G : Graph n) {θ : Phase n} (ha : Aligned θ) (i : ℤ) :
    value G θ (key false i (-i) 0 0)=power θ i := by
  have hz := key_power hn G ha i 0
  simpa [power,av_const hn] using hz

def Band.bound (b : Window) (j : Band) (low : Bool) : ℤ :=
  if low then j.lo b else j.hi b

def signBound (low : Bool) : ℤ := if low then 1 else -1

def rectangle (b : Window) (i j : Band) (a d : Bool) (r : ℤ) : KeyForm :=
  let u := (i.bound b a)^2
  let v := (j.bound b d)^2
  let z := r*signBound a*signBound d
  [(z*10000^4,key false i.freq (-i.freq) j.freq (-j.freq)),
   (-z*10000^2*u,key false j.freq (-j.freq) 0 0),
   (-z*10000^2*v,key false i.freq (-i.freq) 0 0),
   (z*u*v,key false 0 0 0 0)]

theorem side_nonneg {b : Window} {θ : Phase n} (h : b.Holds θ) (i : Band) (a : Bool) :
    0≤(signBound a:ℝ)*(10000^2*power θ i.freq-(i.bound b a:ℝ)^2) := by
  cases a
  · simp only [signBound,Band.bound,Bool.false_eq_true,↓reduceIte,Int.cast_neg,Int.cast_one]
    linarith only [h.high i]
  · simp only [signBound,Band.bound,↓reduceIte,Int.cast_one]
    linarith only [h.low i]

theorem rectangle_nonneg (hn : 0<n) (G : Graph n) {θ : Phase n} {b : Window}
    (h : b.Holds θ) (i j : Band) (a d : Bool) (r : ℕ) :
    0≤evalKey (value G θ) (rectangle b i j a d r) := by
  have h0 : value G θ (key false 0 0 0 0)=1 := by
    simpa only [key,mul_zero] using value_const hn G θ
  simp only [rectangle,evalKey_cons,evalKey_nil,key_power hn G h.aligned,
    key_power_single hn G h.aligned,h0,Int.cast_mul,Int.cast_pow,Int.cast_neg,
    Int.cast_ofNat,Int.cast_natCast]
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) r)
    (mul_nonneg (side_nonneg h i a) (side_nonneg h j d))
  linarith only [hp]

inductive Scalar
  | force (a c d r : ℤ)
  | powerTerm (j : ℤ) (r : ℕ)
  | degreeTerm (r : ℕ)
  | hessian (j : ℤ) (r : ℕ)
  | box (i j : Band) (a d : Bool) (r : ℕ)

def Scalar.term (b : Window) : Scalar → KeyForm
  | .force a c d r => [(r,key true (a+1) (-1) c d),(-r,key true (a-1) 1 c d)]
  | .powerTerm j r => [(r,key false j (-j) 0 0)]
  | .degreeTerm r => Trial.degree.term (0,0) (0,0) r
  | .hessian j r => Trial.hess.term (j,0) (j,0) r
  | .box i j a d r => rectangle b i j a d r

theorem diag_nonneg {α : Type} {K : α → α → ℝ} (h : Positive K) (i : α) :
    0≤K i i := by
  simpa [bil,lin] using h.pos [(i,1)]

theorem Scalar.nonneg (hn : 0<n) (G : Graph n) {θ : Phase n} {b : Window}
    (hw : b.Holds θ) (h : IsLocalMinimum G θ)
    (hd : ∀x,0≤av (degreeWeight G x)) (s : Scalar) :
    0≤evalKey (value G θ) (s.term b) := by
  cases s with
  | force a c d r =>
    simp only [term,evalKey_cons,evalKey_nil,Int.cast_neg]
    have he := force_angular4 G h a c d
    rw [sub_eq_zero.mp he]
    linarith
  | powerTerm j r =>
    simp only [term,evalKey_cons,evalKey_nil,key_power_single hn G hw.aligned,
      Int.cast_natCast,add_zero]
    exact mul_nonneg (Nat.cast_nonneg r) (power_nonneg θ j)
  | degreeTerm r =>
    rw [term,Trial.eval_term,Int.cast_natCast]
    exact mul_nonneg (Nat.cast_nonneg r) (diag_nonneg (Trial.degree.positive G h hd) _)
  | hessian j r =>
    rw [term,Trial.eval_term,Int.cast_natCast]
    exact mul_nonneg (Nat.cast_nonneg r) (diag_nonneg (Trial.hess.positive G h hd) _)
  | box i j a d r => exact rectangle_nonneg hn G hw i j a d r

end KuramotoCore.Round12.Quartic.Gauge

#print axioms KuramotoCore.Round12.Quartic.Gauge.Scalar.nonneg
