import OrderParameters
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

open scoped BigOperators
open Set

namespace KuramotoCore.QuarterCenter

variable {n : ℕ}

noncomputable def c (θ : Phase n) (φ : ℝ) (i : Fin n) : ℝ :=
  max |Real.cos (θ i - φ)| |Real.sin (θ i - φ)|

noncomputable def Y (θ : Phase n) (φ : ℝ) : ℝ := ∑ i, c θ φ i

noncomputable def V (θ : Phase n) (φ : ℝ) : ℝ := ∑ i, (1 / c θ φ i - c θ φ i)

theorem c_nonneg (θ : Phase n) (φ : ℝ) (i : Fin n) : 0 ≤ c θ φ i :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem c_sq_lower (θ : Phase n) (φ : ℝ) (i : Fin n) :
    (1 / 2 : ℝ) ≤ (c θ φ i)^2 := by
  have h0 := c_nonneg θ φ i
  have hc : (Real.cos (θ i - φ))^2 ≤ (c θ φ i)^2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg (Real.cos (θ i - φ))) h0).mpr (le_max_left _ _)
  have hs : (Real.sin (θ i - φ))^2 ≤ (c θ φ i)^2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg (Real.sin (θ i - φ))) h0).mpr (le_max_right _ _)
  nlinarith [Real.sin_sq_add_cos_sq (θ i - φ)]

theorem c_pos (θ : Phase n) (φ : ℝ) (i : Fin n) : 0 < c θ φ i := by
  have := c_nonneg θ φ i
  have := c_sq_lower θ φ i
  nlinarith

theorem c_le_one (θ : Phase n) (φ : ℝ) (i : Fin n) : c θ φ i ≤ 1 :=
  max_le (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)

theorem inv_sqrt_two_le_c (θ : Phase n) (φ : ℝ) (i : Fin n) :
    1 / Real.sqrt 2 ≤ c θ φ i := by
  have hsq : (1 / Real.sqrt 2 : ℝ)^2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hi : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
  have hc := c_nonneg θ φ i
  have hb := c_sq_lower θ φ i
  nlinarith

theorem continuous_c (θ : Phase n) (i : Fin n) : Continuous (fun φ => c θ φ i) := by
  unfold c
  fun_prop

theorem continuous_Y (θ : Phase n) : Continuous (Y θ) := by
  unfold Y
  exact continuous_finset_sum _ (fun i _ => continuous_c θ i)

theorem c_periodic (θ : Phase n) (i : Fin n) :
    Function.Periodic (fun φ => c θ φ i) (2 * Real.pi) := by
  intro φ
  simp only [c, sub_add_eq_sub_sub, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

theorem Y_periodic (θ : Phase n) : Function.Periodic (Y θ) (2 * Real.pi) := by
  intro φ
  unfold Y
  apply Finset.sum_congr rfl
  intro i hi
  exact c_periodic θ i φ

theorem exists_maximizer (θ : Phase n) : ∃ φ : ℝ, ∀ ψ : ℝ, Y θ ψ ≤ Y θ φ := by
  have hcompact := (Y_periodic θ).compact_of_continuous
    (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)) (continuous_Y θ)
  obtain ⟨y, ⟨φ, rfl⟩, hy⟩ := hcompact.exists_isMaxOn
    (Set.range_nonempty (Y θ)) continuous_id.continuousOn
  exact ⟨φ, fun ψ => hy (Set.mem_range_self ψ)⟩

theorem fourth_projection (θ : Phase n) (ψ : ℝ) :
    (∑ i, Real.cos (4 * (θ i - ψ))) =
      cosOrder (fun i => 4 * θ i) * Real.cos (4 * ψ) +
      sinOrder (fun i => 4 * θ i) * Real.sin (4 * ψ) := by
  simp_rw [mul_sub, Real.cos_sub]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  rfl

theorem exists_fourth_aligned (θ : Phase n) :
    ∃ ψ : ℝ, (∑ i, Real.cos (4 * (θ i - ψ))) =
      Real.sqrt (orderNormSq (fun i => 4 * θ i)) := by
  let z : ℂ := ⟨cosOrder (fun i => 4 * θ i), sinOrder (fun i => 4 * θ i)⟩
  refine ⟨Complex.arg z / 4, ?_⟩
  rw [fourth_projection, show 4 * (Complex.arg z / 4) = Complex.arg z by ring]
  have hc : ‖z‖ * Real.cos (Complex.arg z) = cosOrder (fun i => 4 * θ i) :=
    Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * Real.sin (Complex.arg z) = sinOrder (fun i => 4 * θ i) :=
    Complex.norm_mul_sin_arg z
  calc
    _ = ‖z‖ * (Real.sin (Complex.arg z)^2 + Real.cos (Complex.arg z)^2) := by
      rw [← hc, ← hs]
      ring
    _ = ‖z‖ := by rw [Real.sin_sq_add_cos_sq, mul_one]
    _ = _ := by simp [Complex.norm_def, Complex.normSq_apply, z, orderNormSq, pow_two]

theorem fourth_row_identity (θ : Phase n) (φ : ℝ) (i : Fin n) :
    Real.cos (4 * (θ i - φ)) = 8 * (c θ φ i)^4 - 8 * (c θ φ i)^2 + 1 := by
  let x := θ i - φ
  have hc : Real.cos (4 * x) = 8 * ((Real.cos x)^2)^2 - 8 * (Real.cos x)^2 + 1 := by
    rw [show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul, Real.cos_two_mul]
    ring
  have hs : Real.cos (4 * x) = 8 * ((Real.sin x)^2)^2 - 8 * (Real.sin x)^2 + 1 := by
    rw [show (Real.cos x)^2 = 1 - (Real.sin x)^2 by
      nlinarith [Real.sin_sq_add_cos_sq x]] at hc
    nlinarith [hc]
  have hfour : (c θ φ i)^4 = ((c θ φ i)^2)^2 := by ring
  rw [hfour]
  by_cases h : |Real.sin x| ≤ |Real.cos x|
  · have he : (c θ φ i)^2 = (Real.cos x)^2 := by
      change (max |Real.cos x| |Real.sin x|)^2 = _
      rw [max_eq_left h, sq_abs]
    rw [he]
    exact hc
  · have he : (c θ φ i)^2 = (Real.sin x)^2 := by
      change (max |Real.cos x| |Real.sin x|)^2 = _
      rw [max_eq_right (le_of_not_ge h), sq_abs]
    rw [he]
    exact hs

end KuramotoCore.QuarterCenter

#print axioms KuramotoCore.QuarterCenter.exists_maximizer
#print axioms KuramotoCore.QuarterCenter.exists_fourth_aligned
#print axioms KuramotoCore.QuarterCenter.fourth_row_identity
