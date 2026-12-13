import WeakShiftSector

open scoped BigOperators
namespace KuramotoCore.QuarterKernel

noncomputable def weakShiftUnit : ℝ := (1/10^100)/(1+weakShiftBound)
noncomputable def weakShiftRadius : ℝ := weakShiftUnit^2
noncomputable def weakShiftTolerance : ℝ := 10^6*weakShiftUnit

theorem weakShiftUnit_bounds :
    0<weakShiftUnit ∧ weakShiftUnit≤1/10^100 ∧
    weakShiftBound*weakShiftUnit≤1/10^100 := by
  have hK := weakShiftBound_lower
  have hpos : 0<1+weakShiftBound := by linarith only [hK]
  have he : (1+weakShiftBound)*weakShiftUnit=1/10^100 :=
    mul_div_cancel₀ _ (ne_of_gt hpos)
  have hu : 0<weakShiftUnit := div_pos (by norm_num) hpos
  refine ⟨hu,?_,?_⟩
  · linarith only [he,mul_le_mul_of_nonneg_right hK hu.le,hu]
  · linarith only [he,hu]

theorem weakShiftRadius_pos : 0<weakShiftRadius :=
  sq_pos_of_pos weakShiftUnit_bounds.1

theorem weakShiftRadius_tiny : weakShiftRadius≤1/10^200 := by
  have h := pow_le_pow_left₀ weakShiftUnit_bounds.1.le weakShiftUnit_bounds.2.1 2
  change weakShiftUnit^2≤_
  linarith only [h]

theorem weakShiftRadius_bounds :
    weakShiftRadius≤1/10000000000000000000000 ∧
    0≤weakShiftTolerance ∧
    2*weakShiftRadius≤weakShiftTolerance^2/100000000000 ∧
    2*weakShiftRadius≤weakShiftTolerance/1000000 := by
  obtain ⟨hp,hu,_⟩ := weakShiftUnit_bounds
  refine ⟨by linarith only [weakShiftRadius_tiny],?_,?_,?_⟩
  · unfold weakShiftTolerance
    positivity
  · unfold weakShiftRadius weakShiftTolerance
    linarith only [sq_nonneg weakShiftUnit]
  · unfold weakShiftRadius weakShiftTolerance
    linarith only [mul_le_mul_of_nonneg_right hu hp.le,hp]

theorem weakShiftRadius_error :
    200*(48004*weakShiftRadius)+Real.sqrt (6000*(2*weakShiftTolerance+
      112*weakShiftBound*(200*(48004*weakShiftRadius))))≤1/10^40 := by
  obtain ⟨hp,hu,hb⟩ := weakShiftUnit_bounds
  have hbu : weakShiftBound*weakShiftRadius≤1/10^200 := by
    unfold weakShiftRadius
    linarith only [mul_le_mul hb hu hp.le (by norm_num)]
  have ht : weakShiftTolerance≤1/10^94 := by
    unfold weakShiftTolerance
    linarith only [hu]
  have hh : Real.sqrt (6000*(2*weakShiftTolerance+
      112*weakShiftBound*(200*(48004*weakShiftRadius))))≤1/10^43 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num,by linarith only [hbu,ht]⟩
  linarith only [hh,weakShiftRadius_tiny]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.weakShiftRadius_bounds
#print axioms KuramotoCore.QuarterKernel.weakShiftRadius_error
