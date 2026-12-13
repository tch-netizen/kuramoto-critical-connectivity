import CliqueBlowupHessian
import HessianSufficiency

open scoped BigOperators

namespace KuramotoCore.CliqueBlowup

variable {n m : ℕ}

noncomputable def liftGap (n m : ℕ) (κ : ℝ) : ℝ :=
  min ((m : ℝ) * κ / 2) ((m : ℝ) / (2 * (m : ℝ) * (n : ℝ) + 1))

theorem liftGap_pos (hm : 0 < m) {κ : ℝ} (hκ : 0 < κ) : 0 < liftGap n m κ := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  unfold liftGap
  apply lt_min <;> positivity

theorem fiberVariance_nonneg (u : Vertex n m → ℝ) (i : Fin n) : 0 ≤ fiberVariance u i :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem totalVariance_nonneg (u : Vertex n m → ℝ) : 0 ≤ totalVariance u :=
  Finset.sum_nonneg (fun i _ => fiberVariance_nonneg u i)

theorem grounded_norm_bound (hm : 0 < m) (u : Vertex n m → ℝ)
    (i0 : Fin n) (b0 : Fin m) (hanchor : u (i0, b0) = 0) :
    (∑ p : Vertex n m, (u p)^2) ≤
      2 * (m : ℝ) * (∑ i : Fin n, (fiberMean u i - fiberMean u i0)^2) +
        (2 * (m : ℝ) * (n : ℝ) + 1) * totalVariance u := by
  have hx0 : fiberMean u i0 = -fiberDeviation u (i0, b0) := by
    have h := fiber_restore u i0 b0
    rw [hanchor] at h
    linarith
  have h0 : (fiberMean u i0)^2 ≤ totalVariance u := by
    rw [hx0, neg_sq]
    have h1 : (fiberDeviation u (i0, b0))^2 ≤ fiberVariance u i0 := by
      unfold fiberVariance
      exact Finset.single_le_sum
        (fun b _ => sq_nonneg (fiberDeviation u (i0, b))) (Finset.mem_univ b0)
    have h2 : fiberVariance u i0 ≤ totalVariance u :=
      Finset.single_le_sum (fun i _ => fiberVariance_nonneg u i) (Finset.mem_univ i0)
    exact h1.trans h2
  have hmean : (∑ i : Fin n, (fiberMean u i)^2) ≤
      2 * (∑ i : Fin n, (fiberMean u i - fiberMean u i0)^2) +
        2 * (n : ℝ) * (fiberMean u i0)^2 := by
    have ht : (∑ i : Fin n, (fiberMean u i)^2) ≤
        ∑ i : Fin n, (2 * (fiberMean u i - fiberMean u i0)^2 + 2 * (fiberMean u i0)^2) := by
      apply Finset.sum_le_sum
      intro i hi
      nlinarith [sq_nonneg (fiberMean u i - 2 * fiberMean u i0)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
    nlinarith
  have hs := mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hz := mul_le_mul_of_nonneg_left h0 (show (0 : ℝ) ≤ 2 * m * n by positivity)
  rw [total_variance hm]
  nlinarith

theorem hessian_sub_const (G : Graph n) (θ x : Phase n) (c : ℝ) :
    hessianForm G θ (fun i => x i - c) = hessianForm G θ x := by
  classical
  unfold hessianForm
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [show (x i - c) - (x j - c) = x i - x j by ring]

theorem productHessian_lower (G : Graph n) (θ : Phase n) (hm : 0 < m)
    (hrow : ∀ i : Fin n, 0 ≤ ∑ j : Fin n, cosineWeight G θ i j)
    (u : Vertex n m → ℝ) :
    (m : ℝ)^2 * hessianForm G θ (fiberMean u) + (m : ℝ) * totalVariance u ≤
      productHessian G θ u := by
  rw [productHessian_decomposition G θ hm]
  have hV : totalVariance u ≤ ∑ i : Fin n,
      (1 + ∑ j : Fin n, cosineWeight G θ i j) * fiberVariance u i := by
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_nonneg (hrow i) (fiberVariance_nonneg u i)
    nlinarith
  exact add_le_add_left (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg m)) _

theorem product_grounded_gap (G : Graph n) (θ : Phase n) (hm : 0 < m)
    (i0 : Fin n) (b0 : Fin m) (κ : ℝ) (hκ : 0 < κ)
    (hrow : ∀ i : Fin n, 0 ≤ ∑ j : Fin n, cosineWeight G θ i j)
    (hgap : ∀ x : Phase n, x i0 = 0 →
      κ * (∑ i : Fin n, (x i)^2) ≤ hessianForm G θ x)
    (u : Vertex n m → ℝ) (hanchor : u (i0, b0) = 0) :
    liftGap n m κ * (∑ p : Vertex n m, (u p)^2) ≤ productHessian G θ u := by
  have hκ' : 0 < liftGap n m κ := liftGap_pos hm hκ
  have hD : 0 ≤ ∑ i : Fin n, (fiberMean u i - fiberMean u i0)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hW := totalVariance_nonneg u
  have hbase := hgap (fun i => fiberMean u i - fiberMean u i0) (by simp)
  rw [hessian_sub_const] at hbase
  have hbaseScaled := mul_le_mul_of_nonneg_left hbase (sq_nonneg (m : ℝ))
  have hnorm := grounded_norm_bound hm u i0 b0 hanchor
  have hnormScaled := mul_le_mul_of_nonneg_left hnorm hκ'.le
  have hmean := mul_le_mul_of_nonneg_right
    (min_le_left ((m : ℝ) * κ / 2) ((m : ℝ) / (2 * (m : ℝ) * (n : ℝ) + 1)))
    (show (0 : ℝ) ≤ 2 * m by positivity)
  change liftGap n m κ * (2 * (m : ℝ)) ≤ ((m : ℝ) * κ / 2) * (2 * (m : ℝ)) at hmean
  have hmeanScaled := mul_le_mul_of_nonneg_right hmean hD
  have hvar : liftGap n m κ * (2 * (m : ℝ) * (n : ℝ) + 1) ≤ (m : ℝ) := by
    apply (le_div_iff₀ (show (0 : ℝ) < 2 * m * n + 1 by positivity)).mp
    exact min_le_right _ _
  have hvarScaled := mul_le_mul_of_nonneg_right hvar hW
  have hH := productHessian_lower G θ hm hrow u
  nlinarith

theorem graph_grounded_gap (G : Graph n) (θ : Phase n) (hm : 0 < m)
    (i0 : Fin n) (b0 : Fin m) (κ : ℝ) (hκ : 0 < κ)
    (hrow : ∀ i : Fin n, 0 ≤ ∑ j : Fin n, cosineWeight G θ i j)
    (hgap : ∀ x : Phase n, x i0 = 0 →
      κ * (∑ i : Fin n, (x i)^2) ≤ hessianForm G θ x)
    (v : Phase (n * m)) (hv : v (labels (i0, b0)) = 0) :
    liftGap n m κ * (∑ z : Fin (n * m), (v z)^2) ≤
      hessianForm (graph G) (phase θ) v := by
  rw [graph_hessian_eq_product]
  have h := product_grounded_gap G θ hm i0 b0 κ hκ hrow hgap (fun p => v (labels p)) hv
  have hs : (∑ p : Vertex n m, (v (labels p))^2) = ∑ z : Fin (n * m), (v z)^2 :=
    Equiv.sum_comp labels (fun z => (v z)^2)
  rwa [hs] at h

theorem cosineWeight_row_eq (G : Graph n) [DecidableRel G.Adj] (θ : Phase n) (i : Fin n) :
    (∑ j : Fin n, cosineWeight G θ i j) =
      ∑ j : Fin n, if G.Adj i j then Real.cos (θ i - θ j) else 0 := by
  apply Finset.sum_congr rfl
  intro j hj
  unfold cosineWeight
  by_cases h : G.Adj i j <;> simp [h]

/-- Clique blowup preserves a strict grounded stable local minimum. -/
theorem phase_isLocalMinimum_of_strict_gap (G : Graph n) [DecidableRel G.Adj]
    (θ : Phase n) (hm : 0 < m) (i0 : Fin n) (κ : ℝ) (hκ : 0 < κ)
    (hlocal : IsLocalMinimum G θ)
    (hgap : ∀ x : Phase n, x i0 = 0 →
      κ * (∑ i : Fin n, (x i)^2) ≤ hessianForm G θ x) :
    IsLocalMinimum (graph G (m := m)) (phase θ) := by
  let b0 : Fin m := ⟨0, hm⟩
  have hstat (i : Fin n) :
      (∑ j : Fin n, if G.Adj i j then Real.sin (θ i - θ j) else 0) = 0 :=
    (localMinimum_vertex_conditions G hlocal i).1
  have hrow (i : Fin n) : 0 ≤ ∑ j : Fin n, cosineWeight G θ i j := by
    rw [cosineWeight_row_eq]
    exact (localMinimum_vertex_conditions G hlocal i).2
  apply HessianSufficiency.localMinimum_of_grounded_hessian_gap
    (graph G) (phase θ) (labels (i0, b0)) (liftGap n m κ) (liftGap_pos hm hκ)
  · exact phase_stationarity G θ hstat
  · intro v hv
    exact graph_grounded_gap G θ hm i0 b0 κ hκ hrow hgap v hv

end KuramotoCore.CliqueBlowup
