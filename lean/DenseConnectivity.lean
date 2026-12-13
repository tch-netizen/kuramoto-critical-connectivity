import KuramotoCore
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Tactic

namespace KuramotoCore

theorem preconnected_of_minDegree {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (hd : n < 2 * (G.minDegree + 1)) : G.Preconnected := by
  classical
  intro u v
  by_contra hnot
  let C := fun i : Fin n => insert i (G.neighborFinset i)
  have hreach {i j : Fin n} (h : j ∈ C i) : G.Reachable i j := by
    rcases Finset.mem_insert.mp h with h | h
    · subst j
      exact SimpleGraph.Reachable.rfl
    · exact ((G.mem_neighborFinset i j).mp h).reachable
  have hdisj : Disjoint (C u) (C v) := by
    apply Finset.disjoint_left.mpr
    intro w hu hv
    exact hnot ((hreach hu).trans (hreach hv).symm)
  have hcard (i : Fin n) : (C i).card = G.degree i + 1 := by
    rw [Finset.card_insert_of_not_mem (G.not_mem_neighborFinset_self i)]
    rfl
  have hle : (C u ∪ C v).card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ (C u ∪ C v))
  rw [Finset.card_union_of_disjoint hdisj, hcard u, hcard v] at hle
  have hu := G.minDegree_le_degree u
  have hv := G.minDegree_le_degree v
  omega

theorem preconnected_of_connectivity_four_fifths {n : ℕ} (hn : 2 ≤ n) (G : Graph n)
    (h : (4 / 5 : ℝ) ≤ connectivity G) : G.Preconnected := by
  classical
  have hnpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n - 1 by omega)
  have hminR : (4 / 5 : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ (minimumDegree G : ℝ) := by
    exact (le_div_iff₀ hnpos).mp h
  have hnsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simp only [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  rw [hnsub] at hminR
  have hstrict : (n : ℝ) < 2 * ((minimumDegree G : ℝ) + 1) := by
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  apply preconnected_of_minDegree G
  change n < 2 * (minimumDegree G + 1)
  exact_mod_cast hstrict

#print axioms preconnected_of_minDegree
#print axioms preconnected_of_connectivity_four_fifths

end KuramotoCore
