import GaugeQuarticMark

namespace KuramotoCore.Round12.Quartic.Gauge

/-- All interval endpoints are integers in units of one ten-thousandth. -/
structure Window where
  firstLo : ℤ
  firstHi : ℤ
  fourthLo : ℤ
  fourthHi : ℤ

inductive Band
  | one
  | two
  | four

def Band.freq : Band → ℤ
  | .one => 1
  | .two => 2
  | .four => 4

def Band.lo (b : Window) : Band → ℤ
  | .one => b.firstLo
  | .two => 0
  | .four => b.fourthLo

def Band.hi (b : Window) : Band → ℤ
  | .one => b.firstHi
  | .two => 2284
  | .four => b.fourthHi

variable {n : ℕ}

structure Window.Holds (b : Window) (θ : Phase n) : Prop where
  aligned : Aligned θ
  low : ∀j : Band,(j.lo b:ℝ)^2≤10000^2*power θ j.freq
  high : ∀j : Band,10000^2*power θ j.freq≤(j.hi b:ℝ)^2
  left : (b.fourthLo:ℝ)≤10000*fourthMean θ
  right : 10000*fourthMean θ≤(b.fourthHi:ℝ)

inductive Gate
  | low (j : Band)
  | high (j : Band)
  | left
  | right
  | range4

def Gate.marked (b : Window) : Gate → Marked
  | .low j => [(10000^2,.square j.freq),(-(j.lo b)^2,.unit)]
  | .high j => [((j.hi b)^2,.unit),(-(10000^2),.square j.freq)]
  | .left => [(10000,.fourthOrder),(-b.fourthLo,.unit)]
  | .right => [(b.fourthHi,.unit),(-10000,.fourthOrder)]
  | .range4 => [(-(10000^2),.square 4),(10000*(b.fourthLo+b.fourthHi),.fourthOrder),
      (-b.fourthLo*b.fourthHi,.unit)]

theorem Gate.nonneg {b : Window} {θ : Phase n} (h : b.Holds θ) (g : Gate) :
    0≤totalAmount θ (g.marked b) := by
  cases g with
  | low j =>
    simp only [marked,totalAmount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Atom.amount,Int.cast_pow,Int.cast_ofNat,Int.cast_neg]
    linarith only [h.low j]
  | high j =>
    simp only [marked,totalAmount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Atom.amount,Int.cast_pow,Int.cast_ofNat,Int.cast_neg]
    linarith only [h.high j]
  | left =>
    simp only [marked,totalAmount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Atom.amount,Int.cast_ofNat,Int.cast_neg]
    linarith only [h.left]
  | right =>
    simp only [marked,totalAmount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Atom.amount,Int.cast_ofNat,Int.cast_neg]
    linarith only [h.right]
  | range4 =>
    simp only [marked,totalAmount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Atom.amount,Int.cast_pow,Int.cast_ofNat,Int.cast_neg,Int.cast_mul,Int.cast_add,
      fourthMean_square h.aligned]
    linarith only [mul_nonneg (sub_nonneg.mpr h.left) (sub_nonneg.mpr h.right)]

theorem Window.Holds.bounds {b : Window} {θ : Phase n} (h : b.Holds θ)
    (hhi : 0<b.firstHi) : Bounds θ b.firstHi 2284 10000 := by
  refine ⟨hhi,by norm_num,by norm_num,?_,?_⟩
  · have hh := h.high .one
    simp only [Band.hi,Band.freq,Int.cast_ofNat] at hh ⊢
    linarith only [hh]
  · have hh := h.high .two
    simp only [Band.hi,Band.freq,Int.cast_ofNat] at hh ⊢
    linarith only [hh]

end KuramotoCore.Round12.Quartic.Gauge

#print axioms KuramotoCore.Round12.Quartic.Gauge.Gate.nonneg
#print axioms KuramotoCore.Round12.Quartic.Gauge.Window.Holds.bounds
