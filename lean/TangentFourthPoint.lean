import TangentDebtNonneg
import WeakTangentLimits

noncomputable section

namespace KuramotoCore.QuarterKernel.WeakTangent

variable {n : ℕ}

theorem missRow_slack_lower {M : ℝ} (hM : 0<M) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (hshift : shift (masses M B j)≤1/10^30) (i : Fin n) :
    c/2≤missRow M G B j i + rowSlack M G B j i := by
  have hδ := (abs_le.mp ((delta_bound (masses M B j) (j i+2)).trans hshift)).2
  have he : mStar (j i+2)≤1 := by
    unfold mStar
    split
    · change d≤1
      linarith only [d_box.2]
    · exact le_rfl
  unfold delta at hδ
  unfold rowSlack D c
  linarith only [hδ,he,d_box.2,external_nonneg hM B,oppRow_nonneg hM G B j i]

private theorem fourth_active (x y b : ℝ) (hx : |x|≤b) (hy : |y|≤b) :
    x^4+y^4≤4*b^2*(x+w*y)^2+6*(x^2*y^2) := by
  have hx₂ : x^2≤b^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have hy₂ : y^2≤b^2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg _) hy _
  have h₁ : x^2≤2*(x+w*y)^2+2*w^2*y^2 := by nlinarith only [sq_nonneg (x+2*w*y)]
  have h₂ : y^2≤2*(x+w*y)^2+2*x^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right w_sq.1 (sq_nonneg y),sq_nonneg (2*x+w*y)]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg x),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg y),
    mul_le_mul_of_nonneg_right w_sq.2 (mul_nonneg (sq_nonneg x) (sq_nonneg y)),
    mul_le_mul_of_nonneg_right hx₂ (sq_nonneg (x+w*y)),
    mul_le_mul_of_nonneg_right hy₂ (sq_nonneg (x+w*y))]

theorem fourth_missing (p : Fin 4) (x y b : ℝ) (hx : |x|≤b) (hy : |y|≤b) :
    x^4+y^4≤4*b^2*missingDebt p x y+6*(x^2*y^2) := by
  unfold missingDebt
  split
  · exact fourth_active x y b hx hy
  split
  · simpa only [add_comm (y^4),mul_comm (y^2)] using fourth_active y x b hy hx
  · have hx₂ : x^2≤b^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hy₂ : y^2≤b^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
    nlinarith only [mul_le_mul_of_nonneg_right hx₂ (sq_nonneg x),
      mul_le_mul_of_nonneg_right hy₂ (sq_nonneg y),
      mul_nonneg (sq_nonneg x) (sq_nonneg y),
      mul_nonneg (sq_nonneg b) (sq_nonneg x),mul_nonneg (sq_nonneg b) (sq_nonneg y)]

theorem weighted_fourth_missing (p : Fin 4) (x y b r : ℝ) (hx : |x|≤b) (hy : |y|≤b)
    (hr : 0≤r) (hr' : r≤1) :
    r*(x^4+y^4)≤4*b^2*(r*missingDebt p x y)+6*x^2*y^2 := by
  nlinarith only [mul_le_mul_of_nonneg_left (fourth_missing p x y b hx hy) hr,
    mul_le_mul_of_nonneg_right hr' (mul_nonneg (sq_nonneg x) (sq_nonneg y))]

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.missRow_slack_lower
#print axioms KuramotoCore.QuarterKernel.WeakTangent.weighted_fourth_missing
