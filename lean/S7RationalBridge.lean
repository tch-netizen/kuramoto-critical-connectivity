import S7TemplateExists
import RationalTemplateGap

open scoped BigOperators

namespace KuramotoCore.S7Analytic

theorem rational_mass_positive (q : ℚ) (hq : 0 < (q:ℝ)) (i : Fin 7) :
    0 < S7Rational.mass q i := by
  have ht := mass_pos hq i
  rw [← S7Rational.cast_mass] at ht
  exact_mod_cast ht

theorem rational_mass_sum (q : ℚ) (hq : 0 < (q:ℝ)) : ∑ i, S7Rational.mass q i=1 := by
  have ht := mass_sum hq
  simp_rw [← S7Rational.cast_mass] at ht
  exact_mod_cast ht

theorem rational_density_symm (q w h : ℚ) (i j : Fin 7) :
    S7Rational.density q w h i j=S7Rational.density q w h j i := by
  have ht := density_symm (q:ℝ) (w:ℝ) (h:ℝ) i j
  simp_rw [← S7Rational.cast_density] at ht
  exact_mod_cast ht

theorem rational_density_diag (q w h : ℚ) (hq : 0 < (q:ℝ)) (i : Fin 7) :
    S7Rational.density q w h i i=1 := by
  have ht := density_diag hq (w:ℝ) (h:ℝ) i
  rw [← S7Rational.cast_density] at ht
  exact_mod_cast ht

theorem rational_quotient (q w h : ℚ) (y : Fin 7→ℝ) :
    RationalTemplate.quotient (fun i => (S7Rational.mass q i:ℝ))
      (fun i j => (S7Rational.density q w h i j:ℝ)) (phase w h) y=quotient q w h y := by
  unfold RationalTemplate.quotient RationalTemplate.cosine quotient
  simp_rw [S7Rational.cast_mass,S7Rational.cast_density,phase_cos_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem rational_coefficient (q w h : ℚ) (i : Fin 7) :
    RationalTemplate.coefficient (fun j => (S7Rational.mass q j:ℝ))
      (fun j k => (S7Rational.density q w h j k:ℝ)) (phase w h) i=varianceMargin q w h i := by
  unfold RationalTemplate.coefficient RationalTemplate.cosine varianceMargin
  simp_rw [S7Rational.cast_mass,S7Rational.cast_density,phase_cos_sub]

theorem grounded_nonconstant (y : Fin 7→ℝ) (hy : y 0=0) (hpos : 0 < ∑ i, (y i)^2) :
    ∃ i j, y i≠y j := by
  by_contra hn
  push_neg at hn
  have hz : ∀ i, y i=0 := fun i => (hn i 0).trans hy
  simp [hz] at hpos

end KuramotoCore.S7Analytic

#print axioms KuramotoCore.S7Analytic.rational_quotient
#print axioms KuramotoCore.S7Analytic.rational_coefficient
