import QuarterCubicPhysical

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

open Round12.TinyTrial

noncomputable def closedQuarterFlow {n : ℕ} (G : Graph n) (label : Fin n → Fin 4)
    (i : Fin n) (l : Fin 4) : ℝ := internalClosedDegree G (quarterSet label l) i

theorem closedQuarterFlow_eq {n : ℕ} (G : Graph n) (label : Fin n → Fin 4)
    (i : Fin n) (l : Fin 4) :
    closedQuarterFlow G label i l=mainWeight G Finset.univ label i l+
      if label i=l then 1 else 0 := by
  classical
  have hp (j : Fin n) : closedEdge G i j=edge G i j+(if j=i then (1 : ℝ) else 0) := by
    by_cases he : i=j
    · subst j; simp [closedEdge,edge]
    · simp [closedEdge,he,Ne.symm he]
  unfold closedQuarterFlow internalClosedDegree quarterSet mainWeight
  simp only [Finset.sum_filter]
  have ht (j : Fin n) : (if label j=l then closedEdge G i j else 0)=
      (if label j=l then edge G i j else 0)+
      (if j=i then (if label i=l then 1 else 0) else 0) := by
    rw [hp]
    by_cases he : j=i <;> by_cases hl : label j=l <;> simp_all
  simp_rw [ht,Finset.sum_add_distrib]
  congr 1
  simp

theorem closedQuarterFlow_sum {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (label : Fin n → Fin 4) (i : Fin n) :
    (∑ l,closedQuarterFlow G label i l)=(G.degree i : ℝ)+1 := by
  simp_rw [closedQuarterFlow_eq]
  rw [Finset.sum_add_distrib,sum_mainWeight,sum_edge_eq_degree]
  simp

theorem closedQuarterFlow_le_card {n : ℕ} (G : Graph n) (label : Fin n → Fin 4)
    (i : Fin n) (l : Fin 4) :
    closedQuarterFlow G label i l ≤ ((quarterSet label l).card : ℝ) := by
  unfold closedQuarterFlow internalClosedDegree
  calc
    _ ≤ ∑ _j ∈ quarterSet label l,(1 : ℝ) :=
      Finset.sum_le_sum (fun j _ => closedEdge_le_one G i j)
    _ = _ := by simp

theorem closedQuarterFlow_opposite_zero {n : ℕ} (G : Graph n) (θ : Phase n)
    (label : Fin n → Fin 4)
    (hcos : ∀ i j,Real.cos (θ i-θ j)=QuarterSupport.pairCos (label i) (label j))
    (hPSD : ∀ v,0 ≤ hessianForm G θ v) (i : Fin n) :
    closedQuarterFlow G label i (label i+2)=0 := by
  unfold closedQuarterFlow internalClosedDegree
  apply Finset.sum_eq_zero
  intro j hj
  apply closedEdge_zero_of_opposite G θ label hcos hPSD i j
  have hjl := (Finset.mem_filter.mp hj).2
  rw [hjl]
  generalize label i=l
  fin_cases l <;> norm_num [QuarterSupport.pairCos,
    QuarterSupport.quarterCos,QuarterSupport.quarterSin,Fin.add_def]
  rfl

theorem closedQuarterFlow_balance {n : ℕ} (G : Graph n) (θ : Phase n)
    (label : Fin n → Fin 4)
    (hsin : ∀ i j,Real.sin (θ i-θ j)=QuarterSupport.pairSin (label i) (label j))
    (hforce : ∀ i,(∑ j,edge G i j*Real.sin (θ i-θ j))=0) (i : Fin n) :
    closedQuarterFlow G label i (label i+1)=closedQuarterFlow G label i (label i+3) := by
  have hh := quarter_flow_balance G θ label hsin hforce i (label i) rfl
  simp_rw [closedQuarterFlow_eq]
  rw [hh]
  generalize label i=l
  fin_cases l <;> simp +decide

theorem quarter_degree_row {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (θ : Phase n)
    (label : Fin n → Fin 4)
    (hcos : ∀ i j,Real.cos (θ i-θ j)=QuarterSupport.pairCos (label i) (label j))
    (hsin : ∀ i j,Real.sin (θ i-θ j)=QuarterSupport.pairSin (label i) (label j))
    (hPSD : ∀ v,0 ≤ hessianForm G θ v)
    (hforce : ∀ i,(∑ j,edge G i j*Real.sin (θ i-θ j))=0) (i : Fin n) :
    (G.degree i : ℝ)+1=closedQuarterFlow G label i (label i)+
      2*closedQuarterFlow G label i (label i+1) := by
  have hs := closedQuarterFlow_sum G label i
  have hz := closedQuarterFlow_opposite_zero G θ label hcos hPSD i
  have hb := closedQuarterFlow_balance G θ label hsin hforce i
  have hr (l : Fin 4) : (∑ k,closedQuarterFlow G label i k)=
      closedQuarterFlow G label i l+closedQuarterFlow G label i (l+1)+
      closedQuarterFlow G label i (l+2)+closedQuarterFlow G label i (l+3) := by
    let f := closedQuarterFlow G label i
    change (∑ k,f k)=f l+f (l+1)+f (l+2)+f (l+3)
    simp only [Fin.sum_univ_succ]
    fin_cases l
    · change f 0+(f 1+(f 2+(f 3+0)))=f 0+f 1+f 2+f 3
      ring
    · change f 0+(f 1+(f 2+(f 3+0)))=f 1+f 2+f 3+f 0
      ring
    · change f 0+(f 1+(f 2+(f 3+0)))=f 2+f 3+f 0+f 1
      ring
    · change f 0+(f 1+(f 2+(f 3+0)))=f 3+f 0+f 1+f 2
      ring
  rw [hr (label i),hz,← hb] at hs
  linarith only [hs]

/-- Physical exact-quarter PSD and stationarity supply every neighboring-mass
constraint used in the mixed-row Schur certificate. Degrees are closed degrees. -/
theorem physical_parent_neighbor_cap {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (θ : Phase n) (label : Fin n → Fin 4) (μ : ℝ)
    (hcos : ∀ i j,Real.cos (θ i-θ j)=QuarterSupport.pairCos (label i) (label j))
    (hsin : ∀ i j,Real.sin (θ i-θ j)=QuarterSupport.pairSin (label i) (label j))
    (hPSD : ∀ v,0 ≤ hessianForm G θ v)
    (hforce : ∀ i,(∑ j,edge G i j*Real.sin (θ i-θ j))=0)
    (hsurj : Function.Surjective label)
    (hdegree : ∀ i,μ*(n : ℝ) ≤ (G.degree i : ℝ)+1) (l : Fin 4) :
    μ*(n : ℝ) ≤ ((quarterSet label l).card : ℝ)+2*((quarterSet label (l+1)).card : ℝ) ∧
    μ*(n : ℝ) ≤ ((quarterSet label l).card : ℝ)+2*((quarterSet label (l+3)).card : ℝ) := by
  obtain ⟨i,hi⟩ := hsurj l
  have hd := quarter_degree_row G θ label hcos hsin hPSD hforce i
  have hb := closedQuarterFlow_balance G θ label hsin hforce i
  rw [hi] at hd hb
  have hc0 := closedQuarterFlow_le_card G label i l
  have hc1 := closedQuarterFlow_le_card G label i (l+1)
  have hc3 := closedQuarterFlow_le_card G label i (l+3)
  constructor <;> linarith only [hdegree i,hd,hb,hc0,hc1,hc3]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.physical_parent_neighbor_cap
