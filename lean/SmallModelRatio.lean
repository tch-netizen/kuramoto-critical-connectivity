import SmallModel

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc SmallSign

theorem coeff_nonneg {a : Coeff} (h : 0≤a.box.lo) : 0≤a.val := by
  have hs : 0<(SmallSign.scale:ℝ) := by exact_mod_cast SmallSign.scale_pos
  apply nonneg_of_mul_nonneg_left _ hs
  exact (Int.cast_nonneg.mpr h).trans a.fit.1

theorem coeff_pos {a : Coeff} (h : 0<a.box.lo) : 0<a.val := by
  have hs : 0<(SmallSign.scale:ℝ) := by exact_mod_cast SmallSign.scale_pos
  exact (mul_pos_iff_of_pos_right hs).mp ((Int.cast_pos.mpr h).trans_le a.fit.1)

def tick (k : ℤ) := Coeff.rat k (10^24)

def ratioCoeff (v : ℝ) (a b : Coeff) (l h : ℤ) (he : v=a.val/b.val)
    (hc : 0<b.box.lo ∧ 0≤(a-tick l*b).box.lo ∧ 0≤(tick h*b-a).box.lo) : Coeff where
  val := v
  box := ⟨l,h⟩
  fit := by
    have hb := coeff_pos hc.1
    have hl := coeff_nonneg hc.2.1
    have hu := coeff_nonneg hc.2.2
    rw [Coeff.val_sub,Coeff.val_mul] at hl hu
    have hv : (tick l).val≤v ∧ v≤(tick h).val := by
      rw [he,le_div_iff₀ hb,div_le_iff₀ hb]
      exact ⟨sub_nonneg.mp hl,sub_nonneg.mp hu⟩
    have hs : 0<(SmallSign.scale:ℝ) := by exact_mod_cast SmallSign.scale_pos
    have hk (k : ℤ) : (tick k).val=(k:ℝ)/SmallSign.scale := by
      norm_num [tick,SmallSign.scale]
    rw [hk,hk,div_le_iff₀ hs,le_div_iff₀ hs] at hv
    exact hv

theorem ratioCoeff_val (v : ℝ) (a b : Coeff) (l h : ℤ) (he : v=a.val/b.val)
    (hc : 0<b.box.lo ∧ 0≤(a-tick l*b).box.lo ∧ 0≤(tick h*b-a).box.lo) :
    (ratioCoeff v a b l h he hc).val=v := rfl

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.coeff_nonneg
#print axioms KuramotoCore.Round12.SmallArc.coeff_pos
#print axioms KuramotoCore.Round12.SmallArc.ratioCoeff_val
