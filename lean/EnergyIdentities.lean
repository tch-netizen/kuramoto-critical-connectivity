import KuramotoCore
import Mathlib.Tactic

open scoped BigOperators

namespace KuramotoCore

theorem energy_eq_half_ordered_sum {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (θ : Phase n) :
    energy G θ = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      if G.Adj i j then 1 - Real.cos (θ i - θ j) else 0 := by
  classical
  let f := fun i j : Fin n =>
    if i < j ∧ G.Adj i j then 1 - Real.cos (θ i - θ j) else (0 : ℝ)
  have hterm (i j : Fin n) :
      (if G.Adj i j then 1 - Real.cos (θ i - θ j) else 0) = f i j + f j i := by
    by_cases ha : G.Adj i j
    · have hab : i ≠ j := G.ne_of_adj ha
      rcases lt_or_gt_of_ne hab with hij | hji
      · simp [f, ha, hij, not_lt_of_ge (le_of_lt hij)]
      · have hc : Real.cos (θ i - θ j) = Real.cos (θ j - θ i) := by
          rw [← Real.cos_neg (θ i - θ j), neg_sub]
        simp [f, ha, G.adj_symm ha, hji, not_lt_of_ge (le_of_lt hji), hc]
    · have hb : ¬ G.Adj j i := by simpa only [G.adj_comm] using ha
      simp [f, ha, hb]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin n => f j i)]
  have he : energy G θ = ∑ i : Fin n, ∑ j : Fin n, f i j := by
    simp only [energy, f]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i < j ∧ G.Adj i j <;> simp [hij]
  rw [he]
  ring

theorem energy_nonneg {n : ℕ} (G : Graph n) (θ : Phase n) : 0 ≤ energy G θ := by
  classical
  unfold energy
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  split_ifs
  · exact sub_nonneg.mpr (Real.cos_le_one _)
  · exact le_rfl

theorem cos_sub_eq_one_of_synchronous {n : ℕ} {θ : Phase n} (h : Synchronous θ)
    (i j : Fin n) : Real.cos (θ i - θ j) = 1 := by
  obtain ⟨k, hk⟩ := h i j
  rw [hk, mul_comm]
  exact Real.cos_int_mul_two_pi k

theorem energy_eq_zero_of_synchronous {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : Synchronous θ) : energy G θ = 0 := by
  classical
  unfold energy
  simp [cos_sub_eq_one_of_synchronous h]

theorem synchronous_isLocalMinimum {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : Synchronous θ) : IsLocalMinimum G θ := by
  change ∀ᶠ φ in nhds θ, energy G θ ≤ energy G φ
  exact Filter.Eventually.of_forall fun φ => by
    rw [energy_eq_zero_of_synchronous G h]
    exact energy_nonneg G φ

#print axioms energy_eq_half_ordered_sum
#print axioms energy_nonneg
#print axioms cos_sub_eq_one_of_synchronous
#print axioms energy_eq_zero_of_synchronous
#print axioms synchronous_isLocalMinimum

end KuramotoCore
