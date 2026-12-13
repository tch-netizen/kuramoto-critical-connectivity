import HessianNecessity

namespace KuramotoCore

/-- The physical cosine projective test, with every edge counted once. -/
noncomputable def projectiveForm {n : ℕ} (G : Graph n) (θ : Phase n) : ℝ := by
  classical
  exact ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then
    Real.cos (θ i - θ j) * (1 - Real.cos (θ i - θ j)) else 0

theorem circle_chord_sq (a b : ℝ) :
    (Real.cos a - Real.cos b)^2 + (Real.sin a - Real.sin b)^2 =
      2 * (1 - Real.cos (a-b)) := by
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

theorem hessian_circle_directions {n : ℕ} (G : Graph n) (θ : Phase n) :
    hessianForm G θ (fun i => Real.cos (θ i)) +
    hessianForm G θ (fun i => Real.sin (θ i)) = 2 * projectiveForm G θ := by
  classical
  unfold hessianForm projectiveForm
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs
  · rw [← mul_add, circle_chord_sq]
    ring
  · ring

theorem localMinimum_projective_nonneg {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) : 0 ≤ projectiveForm G θ := by
  have hc := localMinimum_hessian_nonneg G h (fun i => Real.cos (θ i))
  have hs := localMinimum_hessian_nonneg G h (fun i => Real.sin (θ i))
  have he := hessian_circle_directions G θ
  linarith

#print axioms localMinimum_projective_nonneg

end KuramotoCore
