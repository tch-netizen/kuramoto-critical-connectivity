import FourthMomentNinety

namespace KuramotoCore.QuarterCenter

theorem scalar_quarter_defect_lower (a : ℝ) (ha : 0 < a)
    (hl : 1/Real.sqrt 2 ≤ a) (hu : a ≤ 1) :
    (4+2*Real.sqrt 2)*(1-a) ≤ 8*a^2*(1+a)*(1-a) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have he : 1/Real.sqrt 2 = Real.sqrt 2/2 := by
    apply (div_eq_iff hs.ne').mpr
    nlinarith
  rw [he] at hl
  have ha2 : 1 ≤ 2*a^2 := by nlinarith
  have hp := mul_nonneg (show 0 ≤ 2*a^2-1 by linarith) (show 0 ≤ 1+a by linarith)
  have hcoef : 4+2*Real.sqrt 2 ≤ 8*a^2*(1+a) := by nlinarith
  exact mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hu)

theorem scalar_quarter_variance_upper (a : ℝ) (ha : 0 < a)
    (hl : 1/Real.sqrt 2 ≤ a) (hu : a ≤ 1) :
    1/a-a ≤ (1+Real.sqrt 2)*(1-a) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hp : 1 ≤ a*Real.sqrt 2 := (div_le_iff₀ hs).mp hl
  have hi : 1/a ≤ Real.sqrt 2 := (div_le_iff₀ ha).mpr (by nlinarith)
  have he : 1/a-a = (1+1/a)*(1-a) := by
    field_simp
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hu)

theorem scalar_quarter_variance_nonneg (a : ℝ) (ha : 0 < a) (hu : a ≤ 1) :
    0 ≤ 1/a-a := by
  have hsq : a^2 ≤ 1 := by nlinarith
  have he : a ≤ 1/a := (le_div_iff₀ ha).mpr (by nlinarith)
  linarith

#print axioms scalar_quarter_defect_lower
#print axioms scalar_quarter_variance_upper
end KuramotoCore.QuarterCenter
