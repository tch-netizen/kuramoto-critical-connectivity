import QuarterEnergy
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Open and closed minimum degree

The usual density threshold above one half implies the closed-degree
inequality and forces every pair of closed neighborhoods to meet.
-/

open Finset
namespace Dynamics.Quarter

noncomputable def delta {n : ℕ} (G : Graph n) : ℕ := by
  classical
  exact G.minDegree

noncomputable def density {n : ℕ} (G : Graph n) : ℝ :=
  (delta G : ℝ) / ((n - 1 : ℕ) : ℝ)

/-- Closed degree above half the graph order implies connectivity. -/
theorem connected_of_closed_degree {n : ℕ} {G : Graph n}
    (hn : 0 < n) (hd : n < 2 * (delta G + 1)) : G.Connected := by
  classical
  let N (i : Fin n) := insert i (G.neighborFinset i)
  have hN (i : Fin n) : delta G + 1 ≤ (N i).card := by
    rw [show N i = insert i (G.neighborFinset i) from rfl,
      card_insert_of_not_mem (G.not_mem_neighborFinset_self i), G.card_neighborFinset_eq_degree]
    exact Nat.add_le_add_right (G.minDegree_le_degree i) 1
  have hr (i k : Fin n) (hk : k ∈ N i) : G.Reachable i k := by
    rcases mem_insert.mp hk with h|h
    · subst k
      exact SimpleGraph.Reachable.rfl
    · exact ((G.mem_neighborFinset i k).mp h).reachable
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨?_⟩
  intro i j
  have hu := card_le_univ (N i ∪ N j)
  rw [Fintype.card_fin] at hu
  have hs := card_union_add_card_inter (N i) (N j)
  have hi := hN i
  have hj := hN j
  have hp : 0 < (N i ∩ N j).card := by omega
  obtain ⟨k,hk⟩ := card_pos.mp hp
  exact (hr i k (mem_inter.mp hk).1).trans (hr j k (mem_inter.mp hk).2).symm

theorem density_bridge {n : ℕ} {m : ℝ} {G : Graph n} (hn : 2 ≤ n)
    (hm : 1/2 < m) (hm' : m ≤ 1) (hd : m ≤ density G) :
    G.Connected ∧ m*(n:ℝ) ≤ (delta G:ℝ)+1 := by
  have hpos : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have hd' := (le_div_iff₀ hpos).mp hd
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at hd'
  have hclosed : m * (n : ℝ) ≤ (delta G : ℝ) + 1 := by linarith only [hd', hm']
  refine ⟨connected_of_closed_degree (by omega) ?_, hclosed⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht : (n : ℝ) < 2 * ((delta G : ℝ) + 1) := by
    linarith only [mul_lt_mul_of_pos_right hm hn', hclosed]
  exact_mod_cast ht

end Dynamics.Quarter

#print axioms Dynamics.Quarter.connected_of_closed_degree
#print axioms Dynamics.Quarter.density_bridge
