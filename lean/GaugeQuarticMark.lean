import GaugeQuarticSpin
import GaugeQuarticAggregate

noncomputable section
namespace KuramotoCore.Round12.Quartic.Gauge
variable {n : ℕ}

def fourthMean (θ : Phase n) := av (fun z=>Real.cos (4*θ z))

theorem fourthMean_square {θ : Phase n} (ha : Aligned θ) :
    power θ 4=fourthMean θ^2 := by
  unfold Aligned at ha
  simp only [power,Int.cast_ofNat,ha,zero_pow (by norm_num : (2:ℕ)≠0),add_zero,fourthMean]

theorem sine_cancel (θ : Phase n) (j : ℤ) :
    (av fun z=>av fun w=>Real.sin (j*θ z-j*θ w))=0 := by
  simp only [Real.sin_sub,av_sub,av_prod]
  ring

theorem mark_power (θ : Phase n) (j : ℤ) (b : ℝ) :
    (av fun z=>av fun w=>Real.cos (tone θ (2*j) z+tone θ (-2*j) w+b))=
      power θ j*Real.cos b := by
  have ht (z w : Fin n) : tone θ (2*j) z+tone θ (-2*j) w=j*θ z-j*θ w := by
    unfold tone
    push_cast
    ring
  have hh : (av fun z=>av fun w=>Real.cos (j*θ z-j*θ w))=power θ j := by
    rw [av_comm,power_cos]
  simp only [ht,Real.cos_add,av_sub,av_mul',hh,sine_cancel,zero_mul,sub_zero]

theorem mark_fourth (hn : 0<n) {θ : Phase n} (ha : Aligned θ) (b : ℝ) :
    (av fun z=>av fun w=>Real.cos (tone θ 8 z+tone θ 0 w+b))=
      fourthMean θ*Real.cos b := by
  have ht (z w : Fin n) : tone θ 8 z+tone θ 0 w=4*θ z := by
    unfold tone
    push_cast
    ring
  unfold Aligned at ha
  simp only [ht,av_const hn,Real.cos_add,av_sub,av_mul',ha,zero_mul,sub_zero,fourthMean]

inductive Atom
  | unit
  | square (k : ℤ)
  | fourthOrder

def Atom.amount (θ : Phase n) : Atom → ℝ
  | .unit => 1
  | .square k => power θ k
  | .fourthOrder => fourthMean θ

def mark (a : Atom) : Key → Key
  | (e,_,_,x,y) => match a with
    | .unit => (e,0,0,x,y)
    | .square j => (e,2*j,-2*j,x,y)
    | .fourthOrder => (e,8,0,x,y)

abbrev Marked := List (ℤ × Atom)

def totalAmount (θ : Phase n) (w : Marked) : ℝ :=
  (List.map (fun p:ℤ × Atom=>(p.1:ℝ)*p.2.amount θ) w).sum

theorem mark_value (hn : 0<n) (G : Graph n) {θ : Phase n} (ha : Aligned θ)
    (a : Atom) (k : Key) :
    value G θ (mark a k)=a.amount θ*value G θ (mark .unit k) := by
  obtain ⟨e,p,q,x,y⟩ := k
  have h0 (i j : Fin n) : tone θ 0 i+tone θ 0 j=0 := by simp [tone]
  cases a
  · simp [Atom.amount]
  · simp only [mark,value_as_waves,add_assoc _ (tone θ x _) (tone θ y _),mark_power,h0,
      zero_add,av_const hn,Atom.amount,←av_mul]
    refine av_congr fun i=>av_congr fun j=>?_
    ring
  · simp only [mark,value_as_waves,add_assoc _ (tone θ x _) (tone θ y _),
      mark_fourth hn ha,h0,zero_add,av_const hn,Atom.amount,←av_mul]
    refine av_congr fun i=>av_congr fun j=>?_
    ring

def tintTerm (w : Marked) (x : ℤ × Key) : KeyForm :=
  List.map (fun p : ℤ × Atom=>(x.1*p.1,mark p.2 x.2)) w

def tint (w : Marked) (l : KeyForm) : KeyForm :=
  l.flatMap (tintTerm w)

theorem tintTerm_value (hn : 0<n) (G : Graph n) {θ : Phase n} (ha : Aligned θ)
    (w : Marked) (x : ℤ × Key) :
    evalKey (value G θ) (tintTerm w x)=
      totalAmount θ w*((x.1:ℝ)*value G θ (mark .unit x.2)) := by
  unfold Marked at w
  induction w with
  | nil => simp [tintTerm,totalAmount]
  | cons p w ih =>
    rw [show tintTerm (p::w) x=(x.1*p.1,mark p.2 x.2)::tintTerm w x by rfl,
      evalKey_cons,ih,mark_value hn G ha p.2,Int.cast_mul]
    simp only [totalAmount,List.map_cons,List.sum_cons]
    ring

theorem tint_value (hn : 0<n) (G : Graph n) {θ : Phase n} (ha : Aligned θ)
    (w : Marked) (l : KeyForm) :
    evalKey (value G θ) (tint w l)=
      totalAmount θ w*evalKey (value G θ ∘ mark .unit) l := by
  induction l with
  | nil => simp [tint]
  | cons x l ih =>
    rw [show tint w (x::l)=tintTerm w x++tint w l by rfl,
      evalKey_append,tintTerm_value hn G ha,ih,evalKey_cons,mul_add]
    rfl

end KuramotoCore.Round12.Quartic.Gauge
end

#print axioms KuramotoCore.Round12.Quartic.Gauge.tint_value
