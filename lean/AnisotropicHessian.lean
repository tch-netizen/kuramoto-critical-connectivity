import CliqueBlowupHessian
import MissingNeighbors

open scoped BigOperators

namespace KuramotoCore

noncomputable def weightedOrderNormSq {n : ℕ} (θ v : Phase n) : ℝ :=
  (∑ i, v i * Real.cos (θ i))^2 + (∑ i, v i * Real.sin (θ i))^2

theorem complete_hessian_identity {n : ℕ} (θ v : Phase n) :
    hessianForm (⊤ : Graph n) θ v =
      (∑ i, cosProjection θ i * (v i)^2) - weightedOrderNormSq θ v := by
  classical
  rw [hessian_eq_half_ordered_sum]
  have htop (i j : Fin n) :
      (if (⊤ : Graph n).Adj i j then Real.cos (θ i - θ j) * (v i - v j)^2 else 0) =
      Real.cos (θ i - θ j) * (v i - v j)^2 := by
    by_cases h : i = j
    · subst j; simp
    · simp [SimpleGraph.top_adj, h]
  have hpair (i j : Fin n) :
      Real.cos (θ i - θ j) * (v i - v j)^2 =
      Real.cos (θ i - θ j) * ((v i)^2 + (v j)^2) -
        2 * ((v i * Real.cos (θ i)) * (v j * Real.cos (θ j))) -
        2 * ((v i * Real.sin (θ i)) * (v j * Real.sin (θ j))) := by
    rw [Real.cos_sub]
    ring
  have hsym (i j : Fin n) : Real.cos (θ i - θ j) = Real.cos (θ j - θ i) := by
    rw [← Real.cos_neg (θ i - θ j), neg_sub]
  simp_rw [htop, hpair, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [CliqueBlowup.symmetric_variance_sum _ _ hsym]
  simp only [← Finset.sum_mul]
  simp_rw [sum_cos_sub]
  unfold weightedOrderNormSq
  ring

theorem hessian_add_compl {n : ℕ} (G : Graph n) (θ v : Phase n) :
    hessianForm G θ v + hessianForm Gᶜ θ v = hessianForm (⊤ : Graph n) θ v := by
  classical
  unfold hessianForm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hij : i < j
  · have hne := ne_of_lt hij
    by_cases ha : G.Adj i j <;> simp [hij, hne, ha, SimpleGraph.compl_adj, SimpleGraph.top_adj]
  · simp [hij]

/-- Missing edges contribute at worst minus twice the missing-degree weighted square norm. -/
theorem complement_hessian_lower {n : ℕ} (G : Graph n) (θ v : Phase n) :
    -2 * (∑ i, missingCount G i * (v i)^2) ≤ hessianForm Gᶜ θ v := by
  classical
  let w : Fin n → Fin n → ℝ := fun i j => if j ≠ i ∧ ¬ G.Adj i j then 1 else 0
  have hsym (i j : Fin n) : w i j = w j i := by
    simp only [w, ne_comm, G.adj_comm]
  have hrow (i : Fin n) : (∑ j, w i j) = missingCount G i := by
    rw [missingCount_eq_sum]
  have hterm (i j : Fin n) :
      -2 * (w i j * ((v i)^2 + (v j)^2)) ≤
        if Gᶜ.Adj i j then Real.cos (θ i - θ j) * (v i - v j)^2 else 0 := by
    have hc : Gᶜ.Adj i j ↔ j ≠ i ∧ ¬ G.Adj i j := by
      simp only [SimpleGraph.compl_adj, ne_comm]
    simp only [hc]
    by_cases h : j ≠ i ∧ ¬ G.Adj i j
    · simp only [w, if_pos h, one_mul]
      have hm := mul_le_mul_of_nonneg_right (Real.neg_one_le_cos (θ i - θ j))
        (sq_nonneg (v i - v j))
      nlinarith [sq_nonneg (v i + v j)]
    · simp [w, h]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hterm i j))
  simp only [← Finset.mul_sum] at hsum
  rw [CliqueBlowup.symmetric_variance_sum _ _ hsym] at hsum
  simp_rw [hrow] at hsum
  rw [hessian_eq_half_ordered_sum]
  linarith

/-- An anisotropic physical stability constraint, retaining the missing degree at each vertex. -/
theorem localMinimum_anisotropic_hessian_bound_missing {n : ℕ} (G : Graph n)
    {θ : Phase n} (hlocal : IsLocalMinimum G θ) (v : Phase n) :
    weightedOrderNormSq θ v ≤ ∑ i, (cosProjection θ i + 2 * missingCount G i) * (v i)^2 := by
  have hnonneg := localMinimum_hessian_nonneg G hlocal v
  have hmissing := complement_hessian_lower G θ v
  have hsplit := hessian_add_compl G θ v
  rw [complete_hessian_identity] at hsplit
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- Every real test vector gives a necessary matrix inequality at a physical local minimum. -/
theorem localMinimum_anisotropic_hessian_bound {n : ℕ} (G : Graph n)
    {θ : Phase n} (hlocal : IsLocalMinimum G θ) (q : ℝ)
    (hmiss : ∀ i, missingCount G i ≤ q) (v : Phase n) :
    weightedOrderNormSq θ v ≤ ∑ i, (cosProjection θ i + 2 * q) * (v i)^2 := by
  apply (localMinimum_anisotropic_hessian_bound_missing G hlocal v).trans
  apply Finset.sum_le_sum
  intro i hi
  have hh := mul_le_mul_of_nonneg_right (hmiss i) (sq_nonneg (v i))
  nlinarith

theorem localMinimum_harmonic_direction_bound {n : ℕ} (G : Graph n)
    {θ : Phase n} (hlocal : IsLocalMinimum G θ) (q : ℝ)
    (hmiss : ∀ i, missingCount G i ≤ q) (φ : ℝ) :
    (∑ i, Real.cos (θ i - φ) * Real.cos (θ i))^2 +
      (∑ i, Real.cos (θ i - φ) * Real.sin (θ i))^2 ≤
      ∑ i, (cosProjection θ i + 2 * q) * (Real.cos (θ i - φ))^2 :=
  localMinimum_anisotropic_hessian_bound G hlocal q hmiss (fun i => Real.cos (θ i - φ))

end KuramotoCore

#print axioms KuramotoCore.complete_hessian_identity
#print axioms KuramotoCore.complement_hessian_lower
#print axioms KuramotoCore.localMinimum_anisotropic_hessian_bound
#print axioms KuramotoCore.localMinimum_harmonic_direction_bound
