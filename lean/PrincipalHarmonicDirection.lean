import AnisotropicHessian
import SecondMomentProjection
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open scoped BigOperators

namespace KuramotoCore.PrincipalHarmonic

variable {n : ℕ}

theorem cosOrder_sub (θ : Phase n) (φ : ℝ) :
    cosOrder (fun i => θ i - φ) = cosOrder θ * Real.cos φ + sinOrder θ * Real.sin φ := by
  unfold cosOrder sinOrder
  simp_rw [Real.cos_sub, Finset.sum_add_distrib, ← Finset.sum_mul]

theorem sinOrder_sub (θ : Phase n) (φ : ℝ) :
    sinOrder (fun i => θ i - φ) = sinOrder θ * Real.cos φ - cosOrder θ * Real.sin φ := by
  unfold cosOrder sinOrder
  simp_rw [Real.sin_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]

theorem weightedOrderNormSq_sub (θ v : Phase n) (φ : ℝ) :
    weightedOrderNormSq (fun i => θ i - φ) v = weightedOrderNormSq θ v := by
  unfold weightedOrderNormSq
  simp_rw [Real.cos_sub, Real.sin_sub, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  calc
    _ = ((∑ i, v i * Real.cos (θ i))^2 + (∑ i, v i * Real.sin (θ i))^2) *
        (Real.sin φ^2 + Real.cos φ^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- A real center diagonalizes the physical second-harmonic covariance, including zero order. -/
theorem exists_second_aligned (θ : Phase n) :
    ∃ φ : ℝ, cosOrder (fun i => 2 * (θ i - φ)) = secondNorm θ ∧
      sinOrder (fun i => 2 * (θ i - φ)) = 0 := by
  let z : ℂ := ⟨cosOrder (fun i => 2 * θ i), sinOrder (fun i => 2 * θ i)⟩
  have hn : ‖z‖ = secondNorm θ := by
    simp [Complex.norm_def, Complex.normSq_apply, z, secondNorm, orderNormSq, pow_two]
  have hc : secondNorm θ * Real.cos (Complex.arg z) = cosOrder (fun i => 2 * θ i) := by
    simpa only [hn] using Complex.norm_mul_cos_arg z
  have hs : secondNorm θ * Real.sin (Complex.arg z) = sinOrder (fun i => 2 * θ i) := by
    simpa only [hn] using Complex.norm_mul_sin_arg z
  refine ⟨Complex.arg z / 2, ?_, ?_⟩
  · simp_rw [mul_sub, show 2 * (Complex.arg z / 2) = Complex.arg z by ring]
    rw [cosOrder_sub, ← hc, ← hs]
    calc
      _ = secondNorm θ * (Real.sin (Complex.arg z)^2 + Real.cos (Complex.arg z)^2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  · simp_rw [mul_sub, show 2 * (Complex.arg z / 2) = Complex.arg z by ring]
    rw [sinOrder_sub, ← hc, ← hs]
    ring

theorem aligned_cosine_square_sum (θ : Phase n) (φ : ℝ)
    (hc : cosOrder (fun i => 2 * (θ i - φ)) = secondNorm θ) :
    (∑ i, (Real.cos (θ i - φ))^2) = ((n : ℝ) + secondNorm θ) / 2 := by
  have ht (i : Fin n) : Real.cos (2 * (θ i - φ)) = 2 * (Real.cos (θ i - φ))^2 - 1 :=
    Real.cos_two_mul _
  have hsum := congrArg (fun f : Fin n → ℝ => ∑ i, f i) (funext ht)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  change cosOrder (fun i => 2 * (θ i - φ)) = 2 * (∑ i, (Real.cos (θ i - φ))^2) - (n : ℝ) at hsum
  rw [hc] at hsum
  linarith

theorem aligned_cosine_sine_sum (θ : Phase n) (φ : ℝ)
    (hs : sinOrder (fun i => 2 * (θ i - φ)) = 0) :
    (∑ i, Real.cos (θ i - φ) * Real.sin (θ i - φ)) = 0 := by
  have ht (i : Fin n) : Real.sin (2 * (θ i - φ)) =
      2 * (Real.cos (θ i - φ) * Real.sin (θ i - φ)) := by
    rw [Real.sin_two_mul]
    ring
  have hsum := congrArg (fun f : Fin n → ℝ => ∑ i, f i) (funext ht)
  simp only [← Finset.mul_sum] at hsum
  change sinOrder (fun i => 2 * (θ i - φ)) =
    2 * (∑ i, Real.cos (θ i - φ) * Real.sin (θ i - φ)) at hsum
  rw [hs] at hsum
  linarith

/-- The principal harmonic test has square norm lambda and weighted order norm lambda squared. -/
theorem exists_principal_direction (θ : Phase n) :
    ∃ φ : ℝ,
      (∑ i, (Real.cos (θ i - φ))^2) = ((n : ℝ) + secondNorm θ) / 2 ∧
      weightedOrderNormSq θ (fun i => Real.cos (θ i - φ)) =
        (((n : ℝ) + secondNorm θ) / 2)^2 := by
  obtain ⟨φ, hc, hs⟩ := exists_second_aligned θ
  have hcos := aligned_cosine_square_sum θ φ hc
  have hsin := aligned_cosine_sine_sum θ φ hs
  refine ⟨φ, hcos, ?_⟩
  rw [← weightedOrderNormSq_sub θ (fun i => Real.cos (θ i - φ)) φ]
  simp only [weightedOrderNormSq, ← pow_two, hcos, hsin, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero]

end KuramotoCore.PrincipalHarmonic

#print axioms KuramotoCore.PrincipalHarmonic.exists_second_aligned
#print axioms KuramotoCore.PrincipalHarmonic.exists_principal_direction
