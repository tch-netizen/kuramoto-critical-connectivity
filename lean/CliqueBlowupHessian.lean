import CliqueBlowupDefs

open scoped BigOperators

namespace KuramotoCore.CliqueBlowup

variable {n m : ℕ}

noncomputable def fiberMean (u : Vertex n m → ℝ) (i : Fin n) : ℝ :=
  (1 / (m : ℝ)) * ∑ b : Fin m, u (i, b)

noncomputable def fiberDeviation (u : Vertex n m → ℝ) (p : Vertex n m) : ℝ :=
  u p - fiberMean u p.1

noncomputable def fiberVariance (u : Vertex n m → ℝ) (i : Fin n) : ℝ :=
  ∑ b : Fin m, (fiberDeviation u (i, b))^2

noncomputable def totalVariance (u : Vertex n m → ℝ) : ℝ :=
  ∑ i : Fin n, fiberVariance u i

noncomputable def cosineWeight (G : Graph n) (θ : Phase n) (i j : Fin n) : ℝ := by
  classical
  exact if G.Adj i j then Real.cos (θ i - θ j) else 0

noncomputable def productHessian (G : Graph n) (θ : Phase n) (u : Vertex n m → ℝ) : ℝ := by
  classical
  exact (1 / 2 : ℝ) * ∑ x : Vertex n m, ∑ y : Vertex n m,
    if (productGraph G).Adj x y then Real.cos (θ x.1 - θ y.1) * (u x - u y)^2 else 0

theorem fiberMean_sum (hm : 0 < m) (u : Vertex n m → ℝ) (i : Fin n) :
    ∑ b : Fin m, u (i, b) = (m : ℝ) * fiberMean u i := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  unfold fiberMean
  field_simp

theorem fiberDeviation_sum (hm : 0 < m) (u : Vertex n m → ℝ) (i : Fin n) :
    ∑ b : Fin m, fiberDeviation u (i, b) = 0 := by
  simp [fiberDeviation, Finset.sum_sub_distrib, fiberMean_sum hm]

theorem fiber_restore (u : Vertex n m → ℝ) (i : Fin n) (b : Fin m) :
    u (i, b) = fiberMean u i + fiberDeviation u (i, b) := by unfold fiberDeviation; ring

theorem fiber_variance (hm : 0 < m) (u : Vertex n m → ℝ) (i : Fin n) :
    ∑ b : Fin m, (u (i, b))^2 = (m : ℝ) * (fiberMean u i)^2 + fiberVariance u i := by
  have ht (b : Fin m) : (u (i, b))^2 = (fiberMean u i)^2 +
      2 * fiberMean u i * fiberDeviation u (i, b) + (fiberDeviation u (i, b))^2 := by
    rw [fiber_restore u i b]
    ring
  simp_rw [ht]
  simp [fiberVariance, Finset.sum_add_distrib, ← Finset.mul_sum, fiberDeviation_sum hm]

theorem total_variance (hm : 0 < m) (u : Vertex n m → ℝ) :
    (∑ p : Vertex n m, (u p)^2) =
      (m : ℝ) * (∑ i : Fin n, (fiberMean u i)^2) + totalVariance u := by
  calc
    _ = ∑ i : Fin n, ((m : ℝ) * (fiberMean u i)^2 + fiberVariance u i) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i hi
      exact fiber_variance hm u i
    _ = _ := by simp [totalVariance, Finset.sum_add_distrib, Finset.mul_sum]

theorem pair_fiber_decomposition (hm : 0 < m) (u : Vertex n m → ℝ) (i j : Fin n) :
    (∑ b : Fin m, ∑ c : Fin m, (u (i, b) - u (j, c))^2) =
      (m : ℝ)^2 * (fiberMean u i - fiberMean u j)^2 +
        (m : ℝ) * fiberVariance u i + (m : ℝ) * fiberVariance u j := by
  have ht (b c : Fin m) : (u (i, b) - u (j, c))^2 =
      (fiberMean u i - fiberMean u j)^2 +
      2 * (fiberMean u i - fiberMean u j) * fiberDeviation u (i, b) -
      2 * (fiberMean u i - fiberMean u j) * fiberDeviation u (j, c) +
      (fiberDeviation u (i, b))^2 + (fiberDeviation u (j, c))^2 -
      2 * fiberDeviation u (i, b) * fiberDeviation u (j, c) := by
    rw [fiber_restore u i b, fiber_restore u j c]
    ring
  simp_rw [ht]
  simp [fiberVariance, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, fiberDeviation_sum hm]
  ring

theorem cosineWeight_symm (G : Graph n) (θ : Phase n) (i j : Fin n) :
    cosineWeight G θ i j = cosineWeight G θ j i := by
  classical
  unfold cosineWeight
  by_cases h : G.Adj i j
  · simp only [h, G.adj_symm h, if_true]
    rw [← Real.cos_neg (θ i - θ j), neg_sub]
  · have h' : ¬ G.Adj j i := by simpa only [G.adj_comm] using h
    simp [h, h']

theorem symmetric_variance_sum (w : Fin n → Fin n → ℝ) (V : Fin n → ℝ)
    (hw : ∀ i j, w i j = w j i) :
    (∑ i : Fin n, ∑ j : Fin n, w i j * (V i + V j)) =
      2 * ∑ i : Fin n, (∑ j : Fin n, w i j) * V i := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin n => w i j * V j)]
  have ht : (∑ j : Fin n, ∑ i : Fin n, w i j * V j) =
      ∑ i : Fin n, ∑ j : Fin n, w i j * V i := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hw j i]
  rw [ht]
  simp only [Finset.sum_mul]
  ring

theorem productHessian_split (G : Graph n) (θ : Phase n) (u : Vertex n m → ℝ) :
    productHessian G θ u =
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ b : Fin m, ∑ c : Fin m, (u (i, b) - u (i, c))^2) +
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        cosineWeight G θ i j * (∑ b : Fin m, ∑ c : Fin m, (u (i, b) - u (j, c))^2) := by
  classical
  have ht (i j : Fin n) (b c : Fin m) :
      (if (productGraph G).Adj (i, b) (j, c) then
        Real.cos (θ i - θ j) * (u (i, b) - u (j, c))^2 else 0) =
      (if i = j then (u (i, b) - u (j, c))^2 else 0) +
        cosineWeight G θ i j * (u (i, b) - u (j, c))^2 := by
    by_cases hij : i = j
    · subst j
      by_cases hbc : b = c
      · subst c; simp [productGraph, cosineWeight]
      · simp [productGraph, cosineWeight, hbc]
    · by_cases hadj : G.Adj i j <;> simp [productGraph, cosineWeight, hij, hadj]
  have hdiag (i : Fin n) (b : Fin m) :
      (∑ j : Fin n, ∑ c : Fin m, if i = j then (u (i, b) - u (j, c))^2 else 0) =
      ∑ c : Fin m, (u (i, b) - u (i, c))^2 := by
    have he (j : Fin n) :
        (∑ c : Fin m, if i = j then (u (i, b) - u (j, c))^2 else 0) =
        if i = j then ∑ c : Fin m, (u (i, b) - u (j, c))^2 else 0 := by
      split_ifs <;> simp_all
    simp_rw [he]
    simp
  have hcross (i : Fin n) :
      (∑ b : Fin m, ∑ j : Fin n, ∑ c : Fin m,
        cosineWeight G θ i j * (u (i, b) - u (j, c))^2) =
      ∑ j : Fin n, cosineWeight G θ i j *
        (∑ b : Fin m, ∑ c : Fin m, (u (i, b) - u (j, c))^2) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  unfold productHessian
  simp only [Fintype.sum_prod_type]
  simp_rw [ht, Finset.sum_add_distrib, hdiag, hcross]
  ring

theorem hessian_eq_weighted (G : Graph n) (θ x : Phase n) :
    hessianForm G θ x = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      cosineWeight G θ i j * (x i - x j)^2 := by
  classical
  rw [hessian_eq_half_ordered_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  unfold cosineWeight
  split_ifs <;> ring

theorem productHessian_decomposition (G : Graph n) (θ : Phase n)
    (hm : 0 < m) (u : Vertex n m → ℝ) :
    productHessian G θ u = (m : ℝ)^2 * hessianForm G θ (fiberMean u) +
      (m : ℝ) * ∑ i : Fin n,
        (1 + ∑ j : Fin n, cosineWeight G θ i j) * fiberVariance u i := by
  rw [productHessian_split]
  simp_rw [pair_fiber_decomposition hm]
  have ht (i j : Fin n) :
      cosineWeight G θ i j * ((m : ℝ)^2 * (fiberMean u i - fiberMean u j)^2 +
        (m : ℝ) * fiberVariance u i + (m : ℝ) * fiberVariance u j) =
      (m : ℝ)^2 * (cosineWeight G θ i j * (fiberMean u i - fiberMean u j)^2) +
        (m : ℝ) * (cosineWeight G θ i j * (fiberVariance u i + fiberVariance u j)) := by ring
  simp_rw [ht]
  simp only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_add,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [symmetric_variance_sum _ _ (cosineWeight_symm G θ), hessian_eq_weighted]
  simp only [add_mul, one_mul, Finset.sum_add_distrib]
  ring

theorem graph_hessian_eq_product (G : Graph n) (θ : Phase n) (v : Phase (n * m)) :
    hessianForm (graph G) (phase θ) v = productHessian G θ (fun p => v (labels p)) := by
  classical
  rw [graph, hessian_comap_equiv]
  unfold productHessian
  simp [phase]

end KuramotoCore.CliqueBlowup
