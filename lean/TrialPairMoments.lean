import QuarterTrial

open scoped BigOperators

namespace KuramotoCore.Round12

/-- Ordered weighted fourth-difference identity, including all normalization
factors explicitly. No limiting measure or graphon hypothesis is used. -/
theorem weighted_fourth_difference {ι : Type*} [Fintype ι] (w t : ι → ℝ) :
    (∑ a, ∑ b, w a*w b*(t a-t b)^4) =
      2*(∑ a, w a)*(∑ a, w a*t a^4)-
      8*(∑ a, w a*t a)*(∑ a, w a*t a^3)+
      6*(∑ a, w a*t a^2)^2 := by
  have he (a b : ι) : w a*w b*(t a-t b)^4 =
      (w a*t a^4)*w b-4*(w a*t a^3)*(w b*t b)+
      6*(w a*t a^2)*(w b*t b^2)-4*(w a*t a)*(w b*t b^3)+
      w a*(w b*t b^4) := by ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem weighted_mixed_difference {ι : Type*} [Fintype ι] (w t : ι → ℝ) :
    (∑ a, ∑ b, w a*w b*(t a^2+t a*t b+t b^2)*(t a-t b)^2) =
      2*(∑ a, w a)*(∑ a, w a*t a^4)-
      2*(∑ a, w a*t a)*(∑ a, w a*t a^3) := by
  have he (a b : ι) : w a*w b*(t a^2+t a*t b+t b^2)*(t a-t b)^2 =
      (w a*t a^4)*w b-(w a*t a^3)*(w b*t b)-
      (w a*t a)*(w b*t b^3)+w a*(w b*t b^4) := by ring
  simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem centered_pair_moments {ι : Type*} [Fintype ι] (w t : ι → ℝ)
    (hcenter : (∑ a, w a*t a)=0) :
    (∑ a, ∑ b, w a*w b*(t a-t b)^4) =
      2*(∑ a, w a)*(∑ a, w a*t a^4)+6*(∑ a, w a*t a^2)^2 ∧
    (∑ a, ∑ b, w a*w b*(t a^2+t a*t b+t b^2)*(t a-t b)^2) =
      2*(∑ a, w a)*(∑ a, w a*t a^4) := by
  constructor
  · rw [weighted_fourth_difference,hcenter]
    ring
  · rw [weighted_mixed_difference,hcenter]
    ring

end KuramotoCore.Round12

#print axioms KuramotoCore.Round12.weighted_fourth_difference
#print axioms KuramotoCore.Round12.centered_pair_moments
