import QuarterFlowImbalance
import BipartiteRetainedMarginals

open scoped BigOperators

noncomputable section

namespace KuramotoCore.QuarterRepair

/-- Uniform finite repair of four cyclic weighted blocks. Pointwise flow
imbalance≤ηT is repaired by retaining fractional edge weights, with at most
9600η relative loss at each edge. The statement requires actual finite dense
blocks and explicit near-balance; it asserts no global phase localization. -/
theorem four_quarter_repair (N : Fin 4 → ℕ) (hN : ∀ j,0<N j)
    (T η : ℝ) (hT : 0<T) (hη : 0≤η) (hsmall : 9600*η≤1)
    (hsize : ∀ j,T/16≤(N j : ℝ) ∧ (N j : ℝ)≤T)
    (W : (j : Fin 4) → Fin (N j) → Fin (N (j+1)) → ℝ)
    (hW0 : ∀ j i k,0≤W j i k) (hW1 : ∀ j i k,W j i k≤1)
    (hrow : ∀ j i,(5/8 : ℝ)*(N (j+1) : ℝ)≤∑ k,W j i k)
    (hcol : ∀ j k,(5/8 : ℝ)*(N j : ℝ)≤∑ i,W j i k)
    (p q : (j : Fin 4) → Fin (N j) → ℝ)
    (hp : ∀ j i,p j i=∑ k,W j i k)
    (hq : ∀ j k,q (j+1) k=∑ i,W j i k)
    (hnear : ∀ j i,|p j i-q j i|≤η*T) :
    ∃ (F : ℝ) (t : (j : Fin 4) → Fin (N j) → ℝ)
      (V : (j : Fin 4) → Fin (N j) → Fin (N (j+1)) → ℝ),
      (∀ j,(∑ i,t j i)=F) ∧
      (∀ j i k,0≤V j i k ∧ V j i k≤W j i k ∧ (1-9600*η)*W j i k≤V j i k) ∧
      (∀ j i,(∑ k,V j i k)=(1-4800*η)*t j i) ∧
      (∀ j k,(∑ i,V j i k)=(1-4800*η)*t (j+1) k) := by
  classical
  have hflow (j : Fin 4) : (∑ i,p j i)=(∑ k,q (j+1) k) := by
    simp_rw [hp,hq]
    exact Finset.sum_comm
  have hδ : 0≤η*T := mul_nonneg hη hT.le
  have hspread : ∀ j k,(∑ i,min (p j i) (q j i))-
      (∑ i,min (p k i) (q k i))≤2*η*T^2 := by
    have hh := four_group_minimum_spread N p q (η*T) T hδ hT.le
      (fun j => (hsize j).2) hnear hflow
    intro j k
    nlinarith only [hh j k]
  obtain ⟨F,t,htsum,ht⟩ := four_group_targets N hN p q (η*T) (2*η*T^2) hδ hnear hspread
  have hε0 : 0≤600*η := by positivity
  have hεsmall : 16*(600*η)≤1 := by linarith only [hsmall]
  have hblock (j : Fin 4) :
      ∃ V : Fin (N j) → Fin (N (j+1)) → ℝ,
        (∀ i k,0≤V i k ∧ V i k≤W j i k ∧ (1-16*(600*η))*W j i k≤V i k) ∧
        (∀ i,(∑ k,V i k)=(1-8*(600*η))*t j i) ∧
        (∀ k,(∑ i,V i k)=(1-8*(600*η))*t (j+1) k) := by
    apply bipartite_retained_marginals (hN j) (hN (j+1)) (W j) (600*η) hε0 hεsmall
      (hW0 j) (hW1 j) (hrow j) (hcol j) (t j) (t (j+1))
    · intro i
      rw [← hp j i]
      refine ⟨(ht j i).1.1,?_⟩
      exact (ht j i).1.2.trans (target_deficit_six_hundred T (N j : ℝ) (N (j+1) : ℝ) η
        hT hη (hsize j).1 (hsize (j+1)).1)
    · intro k
      rw [← hq j k]
      refine ⟨(ht (j+1) k).2.1,?_⟩
      exact (ht (j+1) k).2.2.trans (target_deficit_six_hundred T (N (j+1) : ℝ) (N j : ℝ) η
        hT hη (hsize (j+1)).1 (hsize j).1)
    · rw [htsum j,htsum (j+1)]
  choose V hV using hblock
  refine ⟨F,t,V,htsum,?_,?_,?_⟩
  · intro j i k
    have hh := (hV j).1 i k
    have hid : 1-16*(600*η)=1-9600*η := by ring
    rw [hid] at hh
    exact hh
  · intro j i
    have hh := (hV j).2.1 i
    have hid : 1-8*(600*η)=1-4800*η := by ring
    rw [hid] at hh
    exact hh
  · intro j k
    have hh := (hV j).2.2 k
    have hid : 1-8*(600*η)=1-4800*η := by ring
    rw [hid] at hh
    exact hh

end KuramotoCore.QuarterRepair

end

#print axioms KuramotoCore.QuarterRepair.four_quarter_repair
