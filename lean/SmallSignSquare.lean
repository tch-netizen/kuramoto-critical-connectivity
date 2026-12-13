import SmallSignOrdinary

namespace KuramotoCore.Round12.SmallSign
open Finset
noncomputable section

def marker (i : Idx) (n : ℕ) : Mat := fun p=>if p=i then n else 0

theorem marker_mass (i : Idx) (n : ℕ) : mass (marker i n)=n := by simp [mass,marker]
theorem marker_word (i : Idx) (n : ℕ) : word (marker i n)=n*B^(code i).val := by
  unfold word marker
  rw [sum_eq_single i] <;> simp_all

theorem marker_dot (i : Idx) (n : ℕ) (r s : ℝ) :
    dot (marker i n) (hm r 1 s 1)=(n:ℝ)*r^i.1.val*s^i.2.val := by
  unfold dot marker
  rw [sum_eq_single i]
  · simp [hm,fac,mul_assoc]
  · intro p _ hp; simp [hp]
  · simp

theorem dot_add (a b : Mat) (f : Idx→ℝ) :
    dot (fun p=>a p+b p) f=dot a f+dot b f := by
  simp only [dot,Nat.cast_add,add_mul,sum_add_distrib]

def sqPos (q : Coeff) : Mat :=
  fun p=>marker (2,0) (pl q*510949930627863315900000) p+
    marker (2,2) (pl q*999000000000000000000000) p

def sqNeg (q : Coeff) : Mat :=
  marker (2,1) (pl q*1428900249420000000000000)

def sqAdd (q : Coeff) : ℕ :=
  pl q*510949930627863315900000*B^2+pl q*999000000000000000000000*B^84
def sqSub (q : Coeff) : ℕ := pl q*1428900249420000000000000*B^43

def sqReady (q m : Coeff) : Bool :=
  decide (0≤q.box.lo) && decide (q.box.lo≤10^40) &&
  decide (715165260000000000000000≤m.box.lo) && decide (m.box.hi≤715165320000000000000000)

variable {q m : Coeff}

theorem sq_light (h : sqReady q m) : Light (sqPos q) (sqAdd q) ∧ Light (sqNeg q) (sqSub q) := by
  simp only [sqReady,Bool.and_eq_true,decide_eq_true_eq] at h
  have hu : pl q≤10^40 := by unfold pl; omega
  constructor
  · constructor
    · unfold sqPos
      rw [mass,sum_add_distrib]
      change mass _+mass _≤_
      rw [marker_mass,marker_mass]
      omega
    · unfold sqPos
      rw [word_add,marker_word,marker_word]
      rfl
  · constructor
    · rw [sqNeg,marker_mass]
      omega
    · rw [sqNeg,marker_word]
      rfl

def minor (s : ℝ) := 999/1000*(s-71516529/100000000)^2-1000*(3/100000000:ℝ)^2

theorem sq_diff (q : Coeff) (r s : ℝ) :
    diff (sqPos q) (sqNeg q) r s=r^2*((pl q:ℝ)*scale*minor s) := by
  unfold diff sqPos sqNeg
  rw [dot_add,marker_dot,marker_dot,marker_dot]
  norm_num [minor,scale]
  ring

theorem minor_le (h : sqReady q m) (s : ℝ) :
    0≤q.val*(s-m.val)^2 ∧
    (pl q:ℝ)*scale*minor s≤(scale:ℝ)^2*(q.val*(s-m.val)^2) := by
  simp only [sqReady,Bool.and_eq_true,decide_eq_true_eq] at h
  have hsc : 0<(scale:ℝ) := by exact_mod_cast scale_pos
  have hz : (pl q:ℝ)≤q.val*scale := by
    unfold pl
    rw [←Int.cast_natCast,Int.toNat_of_nonneg h.1.1.1]
    exact q.fit.1
  have hq : 0≤q.val := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hz) hsc
  have hm : 71516526/100000000≤m.val ∧ m.val≤71516532/100000000 := by
    have hu := (Int.cast_le.mpr h.1.2).trans m.fit.1
    have hv := m.fit.2.trans (Int.cast_le.mpr h.2)
    norm_num [scale] at hu hv
    constructor <;> linarith only [hu,hv]
  have he : (m.val-71516529/100000000)^2≤(3/100000000:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm.1) (sub_nonneg.mpr hm.2)]
  have hi : minor s≤(s-m.val)^2 := by
    unfold minor
    linarith only [he,sq_nonneg (s-71516529/100000000-1000*(m.val-71516529/100000000))]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (pl q:ℝ)*scale*(s-m.val)^2 := mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ q.val*scale*scale*(s-m.val)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz hsc.le) (sq_nonneg _)
    _ = _ := by ring

end

#print axioms marker
#print axioms marker_mass
#print axioms marker_word
#print axioms marker_dot
#print axioms dot_add
#print axioms sqPos
#print axioms sqNeg
#print axioms sqAdd
#print axioms sqSub
#print axioms sqReady
#print axioms sq_light
#print axioms minor
#print axioms sq_diff
#print axioms minor_le

end KuramotoCore.Round12.SmallSign
