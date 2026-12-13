import EnergyIdentities

open scoped BigOperators

namespace KuramotoCore

/-- The core energy expressed in any finite labelling of the vertices. -/
theorem energy_comap_equiv {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) (θ : Phase n) :
    energy (G.comap e.symm) θ = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
      if G.Adj x y then 1 - Real.cos (θ (e x) - θ (e y)) else 0 := by
  classical
  rw [energy_eq_half_ordered_sum]
  congr 1
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← e.sum_comp]
  simp

end KuramotoCore
