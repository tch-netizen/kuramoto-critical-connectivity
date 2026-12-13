import ProjectiveWeightedPairs
import ProjectiveGraphWeights

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.Projective

theorem shiftedPair_symm (j l : Fin 4) (w z a b : ℝ) :
    shiftedPair j l w z a b=shiftedPair l j z w b a := by
  unfold shiftedPair
  rw [numerator_symm]
  ring

theorem nonopposite_shiftedPair_lower (j l : Fin 4) (w z a b : ℝ)
    (hw0 : 0≤w) (hz0 : 0≤z) (hw : w*radical a=1) (hz : z*radical b=1)
    (ha : |a|≤1) (hb : |b|≤1) (hne : l≠j+2) :
    -3*a^2*b^2≤shiftedPair j l w z a b := by
  have hcases : l=j ∨ l=j+1 ∨ l=j+2 ∨ l=j+3 := by
    fin_cases j <;> fin_cases l <;> decide
  rcases hcases with he | he | hfalse | he
  · rw [he]
    have hh := same_shiftedPair_nonneg j w z a b hw0 hz0 hw hz ha hb
    nlinarith only [hh,mul_nonneg (sq_nonneg a) (sq_nonneg b)]
  · rw [he]
    exact adjacent_shiftedPair_lower j w z a b hw0 hz0 hw hz ha hb
  · exact (hne hfalse).elim
  · rw [he]
    have he' : (j+3)+1=j := by fin_cases j <;> decide
    have hh := adjacent_shiftedPair_lower (j+3) z w b a hz0 hw0 hz hw hb ha
    rw [he',shiftedPair_symm] at hh
    nlinarith only [hh]

theorem capacity_scalar_upper (P h R : ℝ) (hP0 : 0≤P) (hP1 : P≤1)
    (hR : 0≤R) (hh : h≤R) : P*h≤R := by
  have h1 := mul_le_mul_of_nonneg_left hh hP0
  have h2 := mul_le_mul_of_nonneg_right hP1 hR
  nlinarith only [h1,h2]

theorem capacity_scalar_lower (P h R : ℝ) (hP0 : 0≤P) (hP1 : P≤1)
    (hR : 0≤R) (hh : -R≤h) : P*h≤h+R := by
  have h1 := mul_nonneg (sub_nonneg.mpr hP1) (show 0≤h+R by linarith only [hh])
  have h2 := mul_nonneg hP0 hR
  nlinarith only [h1,h2]

/-- Pointwise degree-capacity envelope for every pair of actual vertices.
Its quartic error uses the original product capacities. -/
theorem pair_capacity_envelope (j l : Fin 4) (P w z a b : ℝ)
    (hP0 : 0≤P) (hP1 : P≤1)
    (hw0 : 0≤w) (hz0 : 0≤z) (hw : w*radical a=1) (hz : z*radical b=1)
    (ha : |a|≤1) (hb : |b|≤1) :
    P*shiftedPair j l w z a b ≤
      (if l=j+2 then 0 else shiftedPair j l w z a b)+4*a^2*b^2 := by
  by_cases hop : l=j+2
  · subst l
    simp only [if_true,zero_add]
    exact capacity_scalar_upper P _ _ hP0 hP1 (by positivity)
      (opposite_shiftedPair_upper j w z a b hw0 hz0 hw hz ha hb)
  · rw [if_neg hop]
    have hlow := nonopposite_shiftedPair_lower j l w z a b hw0 hz0 hw hz ha hb hop
    have hh := capacity_scalar_lower P (shiftedPair j l w z a b) (3*a^2*b^2)
      hP0 hP1 (by positivity) (by nlinarith only [hlow])
    nlinarith only [hh,mul_nonneg (sq_nonneg a) (sq_nonneg b)]

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.pair_capacity_envelope
