import DenseSharp

namespace KuramotoCore

/-- A finite sum of unit vectors has squared norm at most the square of its
number of summands. The proof is the exact double-cosine identity. -/
theorem phase_subset_norm_sq_le {n : ℕ} (θ : Phase n) (S : Finset (Fin n)) :
    (∑ j ∈ S, Real.cos (θ j))^2 + (∑ j ∈ S, Real.sin (θ j))^2 ≤ (S.card : ℝ)^2 := by
  have he : (∑ j ∈ S, ∑ k ∈ S, Real.cos (θ j - θ k)) =
      (∑ j ∈ S, Real.cos (θ j))^2 + (∑ j ∈ S, Real.sin (θ j))^2 := by
    simp_rw [Real.cos_sub, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  rw [← he]
  calc
    _ ≤ ∑ j ∈ S, ∑ k ∈ S, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro k hk
      exact Real.cos_le_one _
    _ = _ := by simp; ring

noncomputable def missingCos {n : ℕ} (G : Graph n) (θ : Phase n) (i : Fin n) : ℝ := by
  classical
  exact ∑ j : Fin n, if j ≠ i ∧ ¬ G.Adj i j then Real.cos (θ i - θ j) else 0

noncomputable def missingSin {n : ℕ} (G : Graph n) (θ : Phase n) (i : Fin n) : ℝ := by
  classical
  exact ∑ j : Fin n, if j ≠ i ∧ ¬ G.Adj i j then Real.sin (θ i - θ j) else 0

noncomputable def localField {n : ℕ} (G : Graph n) (θ : Phase n) (i : Fin n) : ℝ := by
  classical
  exact 1 + ∑ j : Fin n, if G.Adj i j then Real.cos (θ i - θ j) else 0

theorem missing_vector_norm_sq_le {n : ℕ} (G : Graph n) (θ : Phase n) (i : Fin n) :
    missingCos G θ i ^2 + missingSin G θ i ^2 ≤ missingCount G i ^2 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun j => j ≠ i ∧ ¬ G.Adj i j)
  have hh := phase_subset_norm_sq_le (fun j => θ i - θ j) S
  simpa [S, Finset.sum_filter, missingCos, missingSin, missingCount, Finset.sum_boole] using hh

private theorem sum_phase_row_decomposition {n : ℕ} (G : Graph n)
    [DecidableRel G.Adj] (θ : Phase n) (i : Fin n) (f : ℝ → ℝ) :
    (∑ j : Fin n, f (θ i - θ j)) =
      (∑ j : Fin n, if G.Adj i j then f (θ i - θ j) else 0) +
      (∑ j : Fin n, if j ≠ i ∧ ¬ G.Adj i j then f (θ i - θ j) else 0) + f 0 := by
  classical
  have ht (j : Fin n) : f (θ i - θ j) =
      (if G.Adj i j then f (θ i - θ j) else 0) +
      (if j ≠ i ∧ ¬ G.Adj i j then f (θ i - θ j) else 0) +
      (if j = i then f 0 else 0) := by
    by_cases he : j = i
    · subst j; simp
    · by_cases ha : G.Adj i j <;> simp [he, ha]
  calc
    _ = ∑ j : Fin n, ((if G.Adj i j then f (θ i - θ j) else 0) +
      (if j ≠ i ∧ ¬ G.Adj i j then f (θ i - θ j) else 0) +
      (if j = i then f 0 else 0)) := Finset.sum_congr rfl (fun j _ => ht j)
    _ = _ := by simp [Finset.sum_add_distrib]

theorem cosProjection_field_missing {n : ℕ} (G : Graph n) (θ : Phase n) (i : Fin n) :
    cosProjection θ i = localField G θ i + missingCos G θ i := by
  classical
  rw [← sum_cos_sub, sum_phase_row_decomposition G θ i Real.cos]
  simp only [Real.cos_zero, localField, missingCos]
  ring

theorem localMinimum_missing_sin {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (i : Fin n) : sinProjection θ i = missingSin G θ i := by
  classical
  rw [← sum_sin_sub, sum_phase_row_decomposition G θ i Real.sin]
  rw [(localMinimum_vertex_conditions G h i).1]
  simp only [Real.sin_zero, zero_add, add_zero, missingSin]

theorem localMinimum_field_pos {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (i : Fin n) : 0 < localField G θ i := by
  classical
  have hh := (localMinimum_vertex_conditions G h i).2
  unfold localField
  linarith

/-- The missing-vector disk excludes every nonpositive order-parameter
projection once the global order norm exceeds the missing-neighbor count. -/
theorem positive_projection_of_disk_bound {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (q : ℝ) (hq : 0 ≤ q)
    (hmiss : ∀ i, missingCount G i ≤ q)
    (hr : q^2 < orderNormSq θ) : ∀ i, 0 < cosProjection θ i := by
  intro i
  by_contra hn
  have hcp : cosProjection θ i ≤ 0 := le_of_not_gt hn
  have hf := localMinimum_field_pos G h i
  have hc := cosProjection_field_missing G θ i
  have hs := localMinimum_missing_sin G h i
  have hd := missing_vector_norm_sq_le G θ i
  have hm0 := missingCount_nonneg G i
  have hm := hmiss i
  have hmq : missingCount G i ^2 ≤ q^2 := by nlinarith
  have hcneg : localField G θ i * cosProjection θ i ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hf.le hcp
  have he := projection_sq θ i
  rw [hs] at he
  nlinarith [sq_nonneg (localField G θ i)]

#print axioms missing_vector_norm_sq_le
#print axioms positive_projection_of_disk_bound

end KuramotoCore
