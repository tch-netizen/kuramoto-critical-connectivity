import EnergyIdentities
import CutRotation
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open scoped BigOperators

namespace KuramotoCore

theorem energy_eq_zero_iff_edge_cos_eq_one {n : ℕ} (G : Graph n) (θ : Phase n) :
    energy G θ = 0 ↔ ∀ i j, G.Adj i j → Real.cos (θ i - θ j) = 1 := by
  classical
  rw [energy_eq_half_ordered_sum]
  let f := fun i j : Fin n => if G.Adj i j then 1 - Real.cos (θ i - θ j) else (0 : ℝ)
  have hf (i j : Fin n) : 0 ≤ f i j := by
    dsimp [f]
    split_ifs
    · exact sub_nonneg.mpr (Real.cos_le_one _)
    · exact le_rfl
  constructor
  · intro hz i j ha
    have hsum : ∑ i : Fin n, ∑ j : Fin n, f i j = 0 := by
      change (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, f i j) = 0 at hz
      linarith
    have hi : (∑ j : Fin n, f i j) = 0 :=
      congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (fun i =>
        Finset.sum_nonneg (fun j _ => hf i j))).mp hsum) i
    have hij : f i j = 0 := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (hf i)).mp hi) j
    have heq : 1 = Real.cos (θ i - θ j) := by simpa [f, ha, sub_eq_zero] using hij
    exact heq.symm
  · intro h
    have hterm (i j : Fin n) : f i j = 0 := by
      by_cases ha : G.Adj i j
      · simp [f, ha, h i j ha]
      · simp [f, ha]
    change (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, f i j) = 0
    simp [hterm]

theorem energy_eq_zero_iff_edge_phase {n : ℕ} (G : Graph n) (θ : Phase n) :
    energy G θ = 0 ↔ ∀ i j, G.Adj i j →
      ∃ k : ℤ, θ i - θ j = (2 * Real.pi) * (k : ℝ) := by
  rw [energy_eq_zero_iff_edge_cos_eq_one]
  constructor
  · intro h i j ha
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp (h i j ha)
    exact ⟨k, by simpa [mul_comm] using hk.symm⟩
  · intro h i j ha
    obtain ⟨k, hk⟩ := h i j ha
    apply (Real.cos_eq_one_iff _).mpr
    exact ⟨k, by simpa [mul_comm] using hk.symm⟩

theorem phase_eq_mod_of_walk {n : ℕ} {G : Graph n} {θ : Phase n}
    (h : ∀ i j, G.Adj i j → ∃ k : ℤ, θ i - θ j = (2 * Real.pi) * (k : ℝ))
    {u v : Fin n} (p : G.Walk u v) :
    ∃ k : ℤ, θ u - θ v = (2 * Real.pi) * (k : ℝ) := by
  induction p with
  | nil => exact ⟨0, by simp⟩
  | cons ha p ih =>
    obtain ⟨k, hk⟩ := h _ _ ha
    obtain ⟨l, hl⟩ := ih
    refine ⟨k + l, ?_⟩
    push_cast
    linear_combination hk + hl

theorem energy_eq_zero_iff_synchronous_of_preconnected {n : ℕ} (G : Graph n)
    (hG : G.Preconnected) (θ : Phase n) : energy G θ = 0 ↔ Synchronous θ := by
  constructor
  · intro hz u v
    obtain ⟨p⟩ := hG u v
    exact phase_eq_mod_of_walk ((energy_eq_zero_iff_edge_phase G θ).mp hz) p
  · exact energy_eq_zero_of_synchronous G

theorem global_minimum_iff_energy_zero {n : ℕ} (G : Graph n) (θ : Phase n) :
    (∀ φ : Phase n, energy G θ ≤ energy G φ) ↔ energy G θ = 0 := by
  constructor
  · intro h
    have hzero : Synchronous (fun _ : Fin n => (0 : ℝ)) := by
      intro i j
      exact ⟨0, by simp⟩
    have hle := h (fun _ => 0)
    rw [energy_eq_zero_of_synchronous G hzero] at hle
    exact le_antisymm hle (energy_nonneg G θ)
  · intro hz φ
    rw [hz]
    exact energy_nonneg G φ

theorem global_minimum_iff_synchronous_of_connected {n : ℕ} (G : Graph n)
    (hG : G.Connected) (θ : Phase n) :
    (∀ φ : Phase n, energy G θ ≤ energy G φ) ↔ Synchronous θ := by
  rw [global_minimum_iff_energy_zero, energy_eq_zero_iff_synchronous_of_preconnected G hG.preconnected]

theorem exists_single_edge_cut_of_isBridge {n : ℕ} (G : Graph n) {u v : Fin n}
    (hb : G.IsBridge s(u, v)) :
    ∃ S : Finset (Fin n), u ∈ S ∧ v ∉ S ∧
      ∀ i j, G.Adj i j → i ∈ S → j ∉ S → i = u ∧ j = v := by
  classical
  obtain ⟨huv, hnot⟩ := SimpleGraph.isBridge_iff.mp hb
  let H := G \ SimpleGraph.fromEdgeSet {s(u, v)}
  let S : Finset (Fin n) := Finset.univ.filter (fun w => H.Reachable u w)
  have huS : u ∈ S := by simp [S, SimpleGraph.Reachable.rfl]
  have hvS : v ∉ S := by simpa [S, H] using hnot
  refine ⟨S, huS, hvS, ?_⟩
  intro i j ha hi hj
  have heq : s(i, j) = s(u, v) := by
    by_contra hne
    have hH : H.Adj i j := by
      change G.Adj i j ∧ ¬(SimpleGraph.fromEdgeSet {s(u, v)}).Adj i j
      refine ⟨ha, ?_⟩
      intro hx
      exact hne (by simpa only [Set.mem_singleton_iff] using
        ((SimpleGraph.fromEdgeSet_adj _).mp hx).1)
    have hiR : H.Reachable u i := by simpa [S] using hi
    have hjR := hiR.trans hH.reachable
    exact hj (by simpa [S] using hjR)
  rcases Sym2.eq_iff.mp heq with h | h
  · exact h
  · exact False.elim (hvS (h.1 ▸ hi))

theorem crossing_sum_eq_of_single_edge {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (S : Finset (Fin n)) {u v : Fin n} (hu : u ∈ S) (hv : v ∉ S)
    (ha : G.Adj u v)
    (hs : ∀ i j, G.Adj i j → i ∈ S → j ∉ S → i = u ∧ j = v)
    (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n,
      if i ∈ S ∧ j ∉ S ∧ G.Adj i j then f i j else 0) = f u v := by
  classical
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp [hu, hv, ha]
    · intro j hj hjv
      have hn : ¬(u ∈ S ∧ j ∉ S ∧ G.Adj u j) := by
        rintro ⟨hu', hj', ha'⟩
        exact hjv (hs u j ha' hu' hj').2
      simp [hn]
    · simp
  · intro i hi hiu
    apply Finset.sum_eq_zero
    intro j hj
    have hn : ¬(i ∈ S ∧ j ∉ S ∧ G.Adj i j) := by
      rintro ⟨hi', hj', ha'⟩
      exact hiu (hs i j ha' hi' hj').1
    simp [hn]
  · simp

theorem bridge_aligned_of_localMinimum {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) {u v : Fin n} (hb : G.IsBridge s(u, v)) :
    Real.cos (θ u - θ v) = 1 := by
  classical
  obtain ⟨S, hu, hv, hs⟩ := exists_single_edge_cut_of_isBridge G hb
  have ha := (SimpleGraph.isBridge_iff.mp hb).1
  have hcos : cutCos G θ S = Real.cos (θ u - θ v) := by
    unfold cutCos
    exact crossing_sum_eq_of_single_edge G S hu hv ha hs _
  have hsin : cutSin G θ S = Real.sin (θ u - θ v) := by
    unfold cutSin
    exact crossing_sum_eq_of_single_edge G S hu hv ha hs _
  obtain ⟨hb0, ha0⟩ := localMinimum_cut_conditions G h S
  rw [hcos] at ha0
  rw [hsin] at hb0
  nlinarith [Real.sin_sq_add_cos_sq (θ u - θ v),
    mul_nonneg ha0 (sub_nonneg.mpr (Real.cos_le_one (θ u - θ v)))]

theorem localMinimum_iff_energy_zero_of_acyclic {n : ℕ} (G : Graph n)
    (hG : G.IsAcyclic) (θ : Phase n) : IsLocalMinimum G θ ↔ energy G θ = 0 := by
  constructor
  · intro h
    apply (energy_eq_zero_iff_edge_cos_eq_one G θ).mpr
    intro i j ha
    exact bridge_aligned_of_localMinimum G h
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG ha)
  · intro hz
    change ∀ᶠ φ in nhds θ, energy G θ ≤ energy G φ
    exact Filter.Eventually.of_forall ((global_minimum_iff_energy_zero G θ).mpr hz)

theorem localMinimum_iff_synchronous_of_tree {n : ℕ} (G : Graph n)
    (hG : G.IsTree) (θ : Phase n) : IsLocalMinimum G θ ↔ Synchronous θ := by
  rw [localMinimum_iff_energy_zero_of_acyclic G hG.IsAcyclic,
    energy_eq_zero_iff_synchronous_of_preconnected G hG.isConnected.preconnected]

#print axioms energy_eq_zero_iff_edge_cos_eq_one
#print axioms energy_eq_zero_iff_edge_phase
#print axioms phase_eq_mod_of_walk
#print axioms energy_eq_zero_iff_synchronous_of_preconnected
#print axioms global_minimum_iff_energy_zero
#print axioms global_minimum_iff_synchronous_of_connected
#print axioms exists_single_edge_cut_of_isBridge
#print axioms crossing_sum_eq_of_single_edge
#print axioms bridge_aligned_of_localMinimum
#print axioms localMinimum_iff_energy_zero_of_acyclic
#print axioms localMinimum_iff_synchronous_of_tree

end KuramotoCore
