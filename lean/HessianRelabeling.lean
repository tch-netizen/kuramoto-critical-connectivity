import HessianNecessity

open scoped BigOperators

namespace KuramotoCore

theorem hessian_eq_half_ordered_sum {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (θ v : Phase n) :
    hessianForm G θ v = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      if G.Adj i j then Real.cos (θ i - θ j) * (v i - v j)^2 else 0 := by
  classical
  let f := fun i j : Fin n => if i < j ∧ G.Adj i j then
    Real.cos (θ i - θ j) * (v i - v j)^2 else (0 : ℝ)
  have hterm (i j : Fin n) :
      (if G.Adj i j then Real.cos (θ i - θ j) * (v i - v j)^2 else 0) = f i j + f j i := by
    by_cases ha : G.Adj i j
    · have hab : i ≠ j := G.ne_of_adj ha
      rcases lt_or_gt_of_ne hab with hij | hji
      · simp [f, ha, hij, not_lt_of_ge (le_of_lt hij)]
      · have hc : Real.cos (θ i - θ j) = Real.cos (θ j - θ i) := by
          rw [← Real.cos_neg (θ i - θ j), neg_sub]
        have hv : (v i - v j)^2 = (v j - v i)^2 := by ring
        simp [f, ha, G.adj_symm ha, hji, not_lt_of_ge (le_of_lt hji), hc, hv]
    · have hb : ¬ G.Adj j i := by simpa only [G.adj_comm] using ha
      simp [f, ha, hb]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin n => f j i)]
  have he : hessianForm G θ v = ∑ i : Fin n, ∑ j : Fin n, f i j := by
    simp only [hessianForm, f]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i < j ∧ G.Adj i j <;> simp [hij]
  rw [he]
  ring

theorem hessian_comap_equiv {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) (θ v : Phase n) :
    hessianForm (G.comap e.symm) θ v = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
      if G.Adj x y then Real.cos (θ (e x) - θ (e y)) * (v (e x) - v (e y))^2 else 0 := by
  classical
  rw [hessian_eq_half_ordered_sum]
  congr 1
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← e.sum_comp]
  simp

#print axioms hessian_eq_half_ordered_sum
#print axioms hessian_comap_equiv

end KuramotoCore
