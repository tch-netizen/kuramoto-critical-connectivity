import QuarterRepairTargets

open scoped BigOperators

noncomputable section

namespace KuramotoCore.QuarterRepair

/-- Retain a fractional subgraph with exact target marginals, up to one common
factor1-8ε. Every edge retains at least1-16ε of its original weight. -/
theorem bipartite_retained_marginals {m n : ℕ} (hm : 0<m) (hn : 0<n)
    (W : Fin m → Fin n → ℝ) (ε : ℝ) (hε : 0≤ε) (hsmall : 16*ε≤1)
    (hW0 : ∀ i j,0≤W i j) (hW1 : ∀ i j,W i j≤1)
    (hrow : ∀ i,(5/8 : ℝ)*(n : ℝ)≤∑ j,W i j)
    (hcol : ∀ j,(5/8 : ℝ)*(m : ℝ)≤∑ i,W i j)
    (t : Fin m → ℝ) (s : Fin n → ℝ)
    (ht : ∀ i,0≤(∑ j,W i j)-t i ∧ (∑ j,W i j)-t i≤ε*(n : ℝ))
    (hs : ∀ j,0≤(∑ i,W i j)-s j ∧ (∑ i,W i j)-s j≤ε*(m : ℝ))
    (htotal : (∑ i,t i)=(∑ j,s j)) :
    ∃ V : Fin m → Fin n → ℝ,
      (∀ i j,0≤V i j ∧ V i j≤W i j ∧ (1-16*ε)*W i j≤V i j) ∧
      (∀ i,(∑ j,V i j)=(1-8*ε)*t i) ∧
      (∀ j,(∑ i,V i j)=(1-8*ε)*s j) := by
  have hσ0 : 0≤1-8*ε := by linarith only [hsmall]
  have hσ1 : 1-8*ε≤1 := by linarith only [hε]
  let r : Fin m → ℝ := fun i => (1-8*ε)*((∑ j,W i j)-t i)
  let c : Fin n → ℝ := fun j => (1-8*ε)*((∑ i,W i j)-s j)
  have hr (i : Fin m) : 0≤r i ∧ r i≤ε*(n : ℝ) := by
    have hh := scaled_target_deficit hσ0 hσ1 (ht i).1 (ht i).2
    dsimp only [r]
    constructor <;> nlinarith only [hh.1,hh.2]
  have hc (j : Fin n) : 0≤c j ∧ c j≤ε*(m : ℝ) := by
    have hh := scaled_target_deficit hσ0 hσ1 (hs j).1 (hs j).2
    dsimp only [c]
    constructor <;> nlinarith only [hh.1,hh.2]
  have hbalance : (∑ i,r i)=(∑ j,c j) := by
    dsimp only [r,c]
    simp only [← Finset.mul_sum,Finset.sum_sub_distrib]
    rw [htotal,Finset.sum_comm]
  obtain ⟨Z,hZ,hrZ,hcZ⟩ := dense_bipartite_deletion hm hn W ε hε hsmall
    hW0 hW1 hrow hcol r c hr hc hbalance
  refine ⟨fun i j => W i j-Z i j,?_,?_,?_⟩
  · intro i j
    change 0≤W i j-Z i j ∧ W i j-Z i j≤W i j ∧ (1-16*ε)*W i j≤W i j-Z i j
    constructor
    · exact sub_nonneg.mpr (hZ i j).2.2
    constructor
    · exact sub_le_self _ (hZ i j).1
    · nlinarith only [(hZ i j).2.1]
  · intro i
    rw [Finset.sum_sub_distrib,hrZ]
    dsimp only [r]
    ring
  · intro j
    rw [Finset.sum_sub_distrib,hcZ]
    dsimp only [c]
    ring

end KuramotoCore.QuarterRepair

end

#print axioms KuramotoCore.QuarterRepair.bipartite_retained_marginals
