import CutRotation
import Mathlib.Analysis.Calculus.DSlope

open Filter Topology

namespace KuramotoCore

noncomputable def linearShift {n : ℕ} (θ v : Phase n) (t : ℝ) : Phase n :=
  fun i => θ i + t * v i

/-- The physical Hessian quadratic form, with each undirected edge once. -/
noncomputable def hessianForm {n : ℕ} (G : Graph n) (θ v : Phase n) : ℝ := by
  classical
  exact ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then
    Real.cos (θ i - θ j) * (v i - v j)^2 else 0

private noncomputable def regularizedForm {n : ℕ} (G : Graph n) (θ v : Phase n)
    (t : ℝ) : ℝ := by
  classical
  exact ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then
    Real.cos (θ i - θ j) * (v i - v j)^2 *
      (dslope Real.sin 0 (t * (v i - v j) / 2))^2 else 0

private theorem central_cos_identity (a d t : ℝ) :
    (1 - Real.cos (a + t*d)) + (1 - Real.cos (a - t*d)) - 2*(1-Real.cos a) =
    t^2 * (Real.cos a * d^2 * (dslope Real.sin 0 (t*d/2))^2) := by
  have hs : (t*d/2) * dslope Real.sin 0 (t*d/2) = Real.sin (t*d/2) := by
    simpa using sub_smul_dslope Real.sin 0 (t*d/2)
  have hc : Real.cos (t*d) = 1 - 2 * Real.sin (t*d/2)^2 := by
    have hd := Real.cos_two_mul (t*d/2)
    have ht : 2 * (t*d/2) = t*d := by ring
    rw [ht] at hd
    nlinarith [Real.sin_sq_add_cos_sq (t*d/2)]
  calc
    _ = 2 * Real.cos a * (1 - Real.cos (t*d)) := by
      rw [Real.cos_add, Real.cos_sub]
      ring
    _ = 4 * Real.cos a * ((t*d/2) * dslope Real.sin 0 (t*d/2))^2 := by
      rw [hc, hs]
      ring
    _ = _ := by ring

private theorem continuous_dslope_sin_zero : Continuous (dslope Real.sin 0) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    exact continuousAt_dslope_same.mpr Real.differentiableAt_sin
  · exact (continuousAt_dslope_of_ne hx).mpr Real.continuous_sin.continuousAt

private theorem continuous_regularizedForm {n : ℕ} (G : Graph n) (θ v : Phase n) :
    Continuous (regularizedForm G θ v) := by
  classical
  unfold regularizedForm
  apply continuous_finset_sum
  intro i hi
  apply continuous_finset_sum
  intro j hj
  split_ifs
  · exact continuous_const.mul
      ((continuous_dslope_sin_zero.comp ((continuous_id.mul continuous_const).div_const 2)).pow 2)
  · exact continuous_const

private theorem regularizedForm_zero {n : ℕ} (G : Graph n) (θ v : Phase n) :
    regularizedForm G θ v 0 = hessianForm G θ v := by
  classical
  simp [regularizedForm, hessianForm, dslope_same, Real.deriv_sin]

theorem energy_central_difference {n : ℕ} (G : Graph n) (θ v : Phase n) (t : ℝ) :
    energy G (linearShift θ v t) + energy G (linearShift θ v (-t)) - 2 * energy G θ =
    t^2 * regularizedForm G θ v t := by
  classical
  unfold energy regularizedForm
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs with h
  · have hp : linearShift θ v t i - linearShift θ v t j =
        (θ i - θ j) + t*(v i - v j) := by simp [linearShift]; ring
    have hm : linearShift θ v (-t) i - linearShift θ v (-t) j =
        (θ i - θ j) - t*(v i - v j) := by simp [linearShift]; ring
    rw [hp, hm]
    exact central_cos_identity _ _ _
  · ring

theorem continuous_linearShift {n : ℕ} (θ v : Phase n) :
    Continuous (linearShift θ v) := by
  apply continuous_pi
  intro i
  exact continuous_const.add (continuous_id.mul continuous_const)

/-- The full physical Hessian is positive semidefinite at every local minimum.
The proof uses an exact central difference and its continuous divided-sine
extension, so it includes degenerate minima and arbitrary real directions. -/
theorem localMinimum_hessian_nonneg {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (v : Phase n) : 0 ≤ hessianForm G θ v := by
  have hz : linearShift θ v 0 = θ := by
    funext i
    simp [linearShift]
  have hp : IsLocalMin (energy G) (linearShift θ v 0) := by
    rw [hz]
    exact h
  have hpath := hp.comp_continuous (continuous_linearShift θ v).continuousAt
  have he : ∀ᶠ t : ℝ in 𝓝 0, energy G θ ≤ energy G (linearShift θ v t) := by
    simpa only [IsLocalMin, IsMinFilter, Function.comp_apply, hz] using hpath
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0 : ℝ)
  have hn : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ regularizedForm G θ v t := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,
      (hneg.eventually he).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t hp hm ht
    have hd : 0 ≤ energy G (linearShift θ v t) +
        energy G (linearShift θ v (-t)) - 2 * energy G θ := by linarith
    rw [energy_central_difference] at hd
    exact nonneg_of_mul_nonneg_right hd (sq_pos_of_pos ht)
  have hl : Tendsto (regularizedForm G θ v) (𝓝[>] 0)
      (𝓝 (regularizedForm G θ v 0)) :=
    (continuous_regularizedForm G θ v).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : 0 ≤ regularizedForm G θ v 0 := ge_of_tendsto hl hn
  simpa only [regularizedForm_zero] using hlim

#print axioms energy_central_difference
#print axioms localMinimum_hessian_nonneg

end KuramotoCore
