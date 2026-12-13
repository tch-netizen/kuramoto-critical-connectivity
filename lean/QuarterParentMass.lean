import QuarterRestrictedSpectral

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

def quarterSet {n : ℕ} (label : Fin n → Fin 4) (l : Fin 4) : Finset (Fin n) :=
  Finset.univ.filter (fun i => label i=l)

def evenSet {n : ℕ} (label : Fin n → Fin 4) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (label i).val%2=0)

private theorem opposite_pairCos (l : Fin 4) : QuarterSupport.pairCos (l+2) l = -1 := by
  fin_cases l <;> norm_num [QuarterSupport.pairCos,QuarterSupport.quarterCos,
    QuarterSupport.quarterSin,Fin.add_def]
  rfl

private theorem self_pairCos (l : Fin 4) : QuarterSupport.pairCos l l = 1 := by
  fin_cases l <;> norm_num [QuarterSupport.pairCos,QuarterSupport.quarterCos,QuarterSupport.quarterSin]

theorem closedEdge_zero_of_opposite {n : ℕ} (G : Graph n) (θ : Phase n)
    (label : Fin n → Fin 4)
    (hcos : ∀ i j, Real.cos (θ i-θ j)=QuarterSupport.pairCos (label i) (label j))
    (hPSD : ∀ v, 0 ≤ hessianForm G θ v)
    (i j : Fin n) (hop : QuarterSupport.pairCos (label i) (label j) = -1) :
    closedEdge G i j=0 := by
  classical
  have hne : i≠j := by
    intro he
    subst j
    rw [self_pairCos] at hop
    norm_num at hop
  have had : ¬G.Adj i j := fun h => no_opposite_edge G θ label hcos hPSD i j h hop
  simp [closedEdge,hne,Round12.TinyTrial.edge,had]

theorem quarter_card_upper {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (θ : Phase n)
    (label : Fin n → Fin 4) (μ : ℝ)
    (hcos : ∀ i j, Real.cos (θ i-θ j)=QuarterSupport.pairCos (label i) (label j))
    (hPSD : ∀ v, 0 ≤ hessianForm G θ v) (hsurj : Function.Surjective label)
    (hdegree : ∀ i, μ*(n : ℝ) ≤ (G.degree i : ℝ)+1) (l : Fin 4) :
    ((quarterSet label l).card : ℝ) ≤ (1-μ)*(n : ℝ) := by
  classical
  obtain ⟨i,hi⟩ := hsurj (l+2)
  have hzero : internalClosedDegree G (quarterSet label l) i=0 := by
    unfold internalClosedDegree
    apply Finset.sum_eq_zero
    intro j hj
    apply closedEdge_zero_of_opposite G θ label hcos hPSD i j
    have hjl := (Finset.mem_filter.mp hj).2
    rw [hi,hjl]
    exact opposite_pairCos l
  have hh := internalClosedDegree_lower G (quarterSet label l) μ hdegree i
  rw [hzero] at hh
  linarith only [hh]

theorem evenSet_card {n : ℕ} (label : Fin n → Fin 4) :
    (evenSet label).card=(quarterSet label 0).card+(quarterSet label 2).card := by
  classical
  have he : evenSet label=quarterSet label 0 ∪ quarterSet label 2 := by
    ext i
    simp only [evenSet,quarterSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    generalize label i=l
    fin_cases l <;> decide
  have hd : Disjoint (quarterSet label 0) (quarterSet label 2) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h0 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    have hh : (0 : Fin 4)=2 := h0.symm.trans h2
    exact (by decide : (0 : Fin 4) ≠ 2) hh
  rw [he,Finset.card_union_of_disjoint hd]

theorem outside_evenSet_card {n : ℕ} (label : Fin n → Fin 4) :
    (Round12.TinyTrial.outside (evenSet label)).card=
      (quarterSet label 1).card+(quarterSet label 3).card := by
  classical
  have he : Round12.TinyTrial.outside (evenSet label)=quarterSet label 1 ∪ quarterSet label 3 := by
    ext i
    simp only [Round12.TinyTrial.outside,evenSet,quarterSet,Finset.mem_sdiff,
      Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    generalize label i=l
    fin_cases l <;> decide
  have hd : Disjoint (quarterSet label 1) (quarterSet label 3) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h1 := (Finset.mem_filter.mp hi).2
    have h3 := (Finset.mem_filter.mp hj).2
    have hh : (1 : Fin 4)=3 := h1.symm.trans h3
    exact (by decide : (1 : Fin 4) ≠ 3) hh
  rw [he,Finset.card_union_of_disjoint hd]

theorem opposite_pair_mass_bounds {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (θ : Phase n)
    (label : Fin n → Fin 4) (μ : ℝ)
    (hcos : ∀ i j, Real.cos (θ i-θ j)=QuarterSupport.pairCos (label i) (label j))
    (hPSD : ∀ v, 0 ≤ hessianForm G θ v) (hsurj : Function.Surjective label)
    (hdegree : ∀ i, μ*(n : ℝ) ≤ (G.degree i : ℝ)+1) :
    (2*μ-1)*(n : ℝ) ≤ ((evenSet label).card : ℝ) ∧
      ((evenSet label).card : ℝ) ≤ (2-2*μ)*(n : ℝ) := by
  have hc := quarter_card_upper G θ label μ hcos hPSD hsurj hdegree
  have he : ((evenSet label).card : ℝ)=
      ((quarterSet label 0).card : ℝ)+((quarterSet label 2).card : ℝ) := by
    exact_mod_cast evenSet_card label
  have ho : ((Round12.TinyTrial.outside (evenSet label)).card : ℝ)=
      ((quarterSet label 1).card : ℝ)+((quarterSet label 3).card : ℝ) := by
    exact_mod_cast outside_evenSet_card label
  have htotal : ((Round12.TinyTrial.outside (evenSet label)).card : ℝ)+
      ((evenSet label).card : ℝ)=(n : ℝ) := by
    have hh := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (evenSet label))
    have hn : (Round12.TinyTrial.outside (evenSet label)).card+(evenSet label).card=n := by
      simpa [Round12.TinyTrial.outside] using hh
    exact_mod_cast hn
  constructor <;> nlinarith only [he,ho,htotal,hc 0,hc 1,hc 2,hc 3]

private theorem nonopposite_parity_cos (a b : Fin 4)
    (h : QuarterSupport.pairCos a b ≠ -1) :
    QuarterSupport.pairCos a b=if a.val%2=b.val%2 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [QuarterSupport.pairCos,QuarterSupport.quarterCos,QuarterSupport.quarterSin] at *

/-- Exact physical Hessian as the two internal closed-graph Dirichlet forms,
written in one parity-mask sum. Added self-loops have zero contribution. -/
theorem hessian_internal_parity_sum {n : ℕ} (G : Graph n) (θ : Phase n)
    (label : Fin n → Fin 4)
    (hcos : ∀ i j, Real.cos (θ i-θ j)=QuarterSupport.pairCos (label i) (label j))
    (hPSD : ∀ v, 0 ≤ hessianForm G θ v) (v : Phase n) :
    hessianForm G θ v = (1/2 : ℝ)*∑ i, ∑ j,
      if (label i).val%2=(label j).val%2 then closedEdge G i j*(v i-v j)^2 else 0 := by
  classical
  rw [hessian_eq_half_ordered_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases he : i=j
  · subst j
    simp
  · by_cases had : G.Adj i j
    · have hc := nonopposite_parity_cos (label i) (label j)
        (no_opposite_edge G θ label hcos hPSD i j had)
      simp only [had,if_true,hcos i j,hc,closedEdge,he,if_false,Round12.TinyTrial.edge]
      split_ifs <;> ring
    · simp [had,closedEdge,he,Round12.TinyTrial.edge]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.quarter_card_upper
#print axioms KuramotoCore.QuarterKernel.opposite_pair_mass_bounds
#print axioms KuramotoCore.QuarterKernel.hessian_internal_parity_sum
