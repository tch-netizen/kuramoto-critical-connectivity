import CliqueBlowupHessian
import HessianSufficiency
import Relabeling

open scoped BigOperators

namespace KuramotoCore.CliqueBlowup

variable {n m : ℕ}

theorem uniform_lift_energy (G : Graph n) (θ : Phase n) :
    energy (graph G (m := m)) (phase θ) = (m : ℝ)^2 * energy G θ := by
  classical
  rw [graph, energy_comap_equiv, energy_eq_half_ordered_sum]
  have ht (i j : Fin n) (b c : Fin m) :
      (if (productGraph G).Adj (i, b) (j, c) then
        1 - Real.cos (θ i - θ j) else 0) =
      if G.Adj i j then 1 - Real.cos (θ i - θ j) else 0 := by
    by_cases hij : i = j
    · subst j; simp [productGraph]
    · simp [productGraph, hij]
  simp only [phase, Equiv.symm_apply_apply, Fintype.sum_prod_type]
  simp_rw [ht]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

theorem product_sine_row (G : Graph n) [DecidableRel G.Adj] (θ : Phase n)
    (x : Vertex n m) :
    (∑ y : Vertex n m, if (productGraph G).Adj x y then Real.sin (θ x.1 - θ y.1) else 0) =
      (m : ℝ) * ∑ j : Fin n, if G.Adj x.1 j then Real.sin (θ x.1 - θ j) else 0 := by
  have ht (j : Fin n) (b : Fin m) :
      (if (productGraph G).Adj x (j, b) then Real.sin (θ x.1 - θ j) else 0) =
      if G.Adj x.1 j then Real.sin (θ x.1 - θ j) else 0 := by
    by_cases hj : x.1 = j
    · subst j; simp [productGraph]
    · simp [productGraph, hj]
  rw [Fintype.sum_prod_type]
  simp_rw [ht]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.mul_sum]

theorem lifted_sine_row (G : Graph n) [DecidableRel G.Adj] (θ : Phase n)
    (x : Vertex n m) :
    (∑ z : Fin (n * m), if (graph G).Adj (labels x) z then
      Real.sin (phase θ (labels x) - phase θ z) else 0) =
      (m : ℝ) * ∑ j : Fin n, if G.Adj x.1 j then Real.sin (θ x.1 - θ j) else 0 := by
  rw [← Equiv.sum_comp labels]
  simpa [graph, phase] using product_sine_row G θ x

/-- The linear energy term vanishes in every zero-fiber-sum direction, whether
or not the base phase satisfies stationarity. -/
theorem transverse_linearForm_zero (G : Graph n) [DecidableRel G.Adj]
    (θ : Phase n) (v : Phase (n * m))
    (hzero : ∀ i : Fin n, (∑ b : Fin m, v (labels (i, b))) = 0) :
    HessianSufficiency.linearForm (graph G) (phase θ) v = 0 := by
  rw [HessianSufficiency.linearForm_eq_stationarity, ← Equiv.sum_comp labels,
    Fintype.sum_prod_type]
  simp_rw [lifted_sine_row]
  have ht (i : Fin n) :
      (∑ b : Fin m, v (labels (i, b)) *
        ((m : ℝ) * ∑ j : Fin n, if G.Adj i j then Real.sin (θ i - θ j) else 0)) = 0 := by
    rw [← Finset.sum_mul, hzero]
    simp
  simp_rw [ht]
  simp

theorem fiberMean_zero_of_sum_zero (u : Vertex n m → ℝ)
    (hzero : ∀ i : Fin n, (∑ b : Fin m, u (i, b)) = 0) : fiberMean u = 0 := by
  funext i
  simp [fiberMean, hzero]

theorem product_transverse_hessian_lower (G : Graph n) (θ : Phase n) (hm : 0 < m)
    (u : Vertex n m → ℝ) (hzero : ∀ i : Fin n, (∑ b : Fin m, u (i, b)) = 0)
    (hrow : ∀ i : Fin n, -(1 / 2 : ℝ) ≤ ∑ j : Fin n, cosineWeight G θ i j) :
    (m : ℝ) / 2 * (∑ p : Vertex n m, (u p)^2) ≤ productHessian G θ u := by
  have hmean : fiberMean u = 0 := fiberMean_zero_of_sum_zero u hzero
  have hdev : fiberDeviation u = u := by
    funext p
    simp [fiberDeviation, hmean]
  rw [productHessian_decomposition G θ hm]
  have hH : hessianForm G θ (fiberMean u) = 0 := by
    classical
    simp [hmean, hessianForm]
  rw [hH, mul_zero, zero_add]
  have hs : (1 / 2 : ℝ) * (∑ p : Vertex n m, (u p)^2) ≤
      ∑ i : Fin n, (1 + ∑ j : Fin n, cosineWeight G θ i j) * fiberVariance u i := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hvar : fiberVariance u i = ∑ b : Fin m, (u (i, b))^2 := by
      simp [fiberVariance, hdev]
    rw [hvar]
    have hp : 0 ≤ ∑ b : Fin m, (u (i, b))^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hc := mul_le_mul_of_nonneg_right (hrow i) hp
    nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  nlinarith

theorem graph_transverse_hessian_lower (G : Graph n) (θ : Phase n) (hm : 0 < m)
    (v : Phase (n * m)) (hzero : ∀ i : Fin n, (∑ b : Fin m, v (labels (i, b))) = 0)
    (hrow : ∀ i : Fin n, -(1 / 2 : ℝ) ≤ ∑ j : Fin n, cosineWeight G θ i j) :
    (m : ℝ) / 2 * (∑ z : Fin (n * m), (v z)^2) ≤
      hessianForm (graph G) (phase θ) v := by
  rw [graph_hessian_eq_product]
  have h := product_transverse_hessian_lower G θ hm (fun p => v (labels p)) hzero hrow
  have hs : (∑ p : Vertex n m, (v (labels p))^2) = ∑ z : Fin (n * m), (v z)^2 :=
    Equiv.sum_comp labels (fun z => (v z)^2)
  rwa [hs] at h

end KuramotoCore.CliqueBlowup
