import TrialPairMoments

open scoped BigOperators

namespace KuramotoCore.Round12

noncomputable def adjacentRemainder (x y : ℝ) : ℝ :=
  4*(1-x^2-y^2)*Real.sin (x-y)-
    4*(QuarterTrial.multiplier x-QuarterTrial.multiplier y)*Real.cos (x-y)

theorem adjacentRemainder_bounded_arc (x y D : ℝ) (hxy : |x-y| ≤ D) :
    |adjacentRemainder x y| ≤
      D*((16/45)*(x-y)^4+(8/9)*(x^2+x*y+y^2)*(x-y)^2) := by
  have hC : 0 ≤ x^2+x*y+y^2 := by nlinarith [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]
  have h4 : |x-y|^5 ≤ D*(x-y)^4 := by
    have he : |x-y|^5 = |x-y| * (x-y)^4 := by
      calc
        _ = |x-y| * (|x-y|^2)^2 := by ring
        _ = _ := by rw [sq_abs]; ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hxy (by positivity)
  have h2 : |x-y|^3 ≤ D*(x-y)^2 := by
    have he : |x-y|^3 = |x-y| * (x-y)^2 := by
      calc
        _ = |x-y| * |x-y|^2 := by ring
        _ = _ := by rw [sq_abs]
    rw [he]
    exact mul_le_mul_of_nonneg_right hxy (sq_nonneg _)
  have he := trial_adjacent_remainder_bound x y
  change |adjacentRemainder x y| ≤ _ at he
  calc
    _ ≤ (16/45)*|x-y|^5+(8/9)*(x^2+x*y+y^2)*|x-y|^3 := he
    _ ≤ (16/45)*(D*(x-y)^4)+(8/9)*(x^2+x*y+y^2)*(D*(x-y)^2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left h4 (by norm_num))
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by ring

/-- The full centered weighted remainder estimate. The factor one half converts
ordered pairs to the edge-once normalization used by the frozen energy. -/
theorem centered_weighted_remainder_bound {ι : Type*} [Fintype ι]
    (w t : ι → ℝ) (D : ℝ) (hw : ∀ a, 0 ≤ w a)
    (hcenter : (∑ a, w a*t a)=0) (hD : ∀ a b, |t a-t b| ≤ D) :
    (1/2:ℝ)*(∑ a, ∑ b, w a*w b*|adjacentRemainder (t a) (t b)|) ≤
      D*((56/45)*(∑ a, w a)*(∑ a, w a*t a^4)+(16/15)*(∑ a, w a*t a^2)^2) := by
  have hb : (∑ a, ∑ b, w a*w b*|adjacentRemainder (t a) (t b)|) ≤
      ∑ a, ∑ b, w a*w b*(D*((16/45)*(t a-t b)^4+
        (8/9)*(t a^2+t a*t b+t b^2)*(t a-t b)^2)) := by
    apply Finset.sum_le_sum
    intro a ha
    apply Finset.sum_le_sum
    intro b hb
    exact mul_le_mul_of_nonneg_left (adjacentRemainder_bounded_arc (t a) (t b) D (hD a b))
      (mul_nonneg (hw a) (hw b))
  have he : (∑ a, ∑ b, w a*w b*(D*((16/45)*(t a-t b)^4+
        (8/9)*(t a^2+t a*t b+t b^2)*(t a-t b)^2))) =
      D*((16/45)*(∑ a, ∑ b, w a*w b*(t a-t b)^4)+
        (8/9)*(∑ a, ∑ b, w a*w b*(t a^2+t a*t b+t b^2)*(t a-t b)^2)) := by
    simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
    apply congrArg₂ (·+·)
    all_goals
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      ring
  rw [he] at hb
  obtain ⟨hf,hc⟩ := centered_pair_moments w t hcenter
  rw [hf,hc] at hb
  nlinarith

end KuramotoCore.Round12

#print axioms KuramotoCore.Round12.adjacentRemainder_bounded_arc
#print axioms KuramotoCore.Round12.centered_weighted_remainder_bound
