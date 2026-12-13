import QuarterCubicNormalForm
import StrayTorque

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

open Round12.TinyTrial

noncomputable def weightedQuarterFlow {n : ℕ} (G : Graph n)
    (label : Fin n → Fin 4) (l k : Fin 4) (i : Fin n) : ℝ :=
  if label i=l then mainWeight G Finset.univ label i k else 0

theorem quarter_flow_balance {n : ℕ} (G : Graph n) (θ : Phase n)
    (label : Fin n → Fin 4)
    (hsin : ∀ i j, Real.sin (θ i-θ j)=QuarterSupport.pairSin (label i) (label j))
    (hforce : ∀ i, (∑ j, edge G i j*Real.sin (θ i-θ j))=0)
    (i : Fin n) (l : Fin 4) (hi : label i=l) :
    mainWeight G Finset.univ label i (l+1)=mainWeight G Finset.univ label i (l+3) := by
  have hh := sum_mainWeight_mul G Finset.univ label i
    (fun k => QuarterSupport.pairSin (label i) k)
  have hz : (∑ k, mainWeight G Finset.univ label i k*
      QuarterSupport.pairSin (label i) k)=0 := by
    rw [hh]
    simpa only [hsin] using hforce i
  rw [hi] at hz
  fin_cases l <;>
    norm_num [Fin.sum_univ_succ,QuarterSupport.pairSin,
      QuarterSupport.quarterSin,QuarterSupport.quarterCos] at hz
  · change mainWeight G Finset.univ label i 1=mainWeight G Finset.univ label i 3
    change mainWeight G Finset.univ label i 3+ -mainWeight G Finset.univ label i 1=0 at hz
    linarith only [hz]
  · change mainWeight G Finset.univ label i 2=mainWeight G Finset.univ label i 0
    linarith only [hz]
  · change mainWeight G Finset.univ label i 3=mainWeight G Finset.univ label i 1
    change mainWeight G Finset.univ label i 1+ -mainWeight G Finset.univ label i 3=0 at hz
    linarith only [hz]
  · change mainWeight G Finset.univ label i 0=mainWeight G Finset.univ label i 2
    linarith only [hz]

theorem weightedQuarterFlow_sum_swap {n : ℕ} (G : Graph n)
    (label : Fin n → Fin 4) (l k : Fin 4) :
    (∑ i, weightedQuarterFlow G label l k i)=
      ∑ i, weightedQuarterFlow G label k l i := by
  classical
  have hid (a b : Fin 4) (i : Fin n) : weightedQuarterFlow G label a b i=
      ∑ j, if label i=a ∧ label j=b then edge G i j else 0 := by
    unfold weightedQuarterFlow mainWeight
    by_cases hi : label i=a <;> simp [hi]
  simp_rw [hid]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [edge_symm G j i]
  simp only [and_comm]

theorem even_quarter_total_flow_balance {n : ℕ} (G : Graph n) (θ : Phase n)
    (label : Fin n → Fin 4)
    (hsin : ∀ i j, Real.sin (θ i-θ j)=QuarterSupport.pairSin (label i) (label j))
    (hforce : ∀ i, (∑ j, edge G i j*Real.sin (θ i-θ j))=0) :
    (∑ i, weightedQuarterFlow G label 0 1 i)=
      ∑ i, weightedQuarterFlow G label 2 1 i := by
  rw [weightedQuarterFlow_sum_swap G label 0 1,
    weightedQuarterFlow_sum_swap G label 2 1]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hl : label i=1
  · have hh := quarter_flow_balance G θ label hsin hforce i 1 hl
    change mainWeight G Finset.univ label i 2=mainWeight G Finset.univ label i 0 at hh
    simpa [weightedQuarterFlow,hl] using hh.symm
  · simp [weightedQuarterFlow,hl]

def quarterCubicSide (li lj : Fin 4) (xi b d : ℝ) : ℝ :=
  if li=0 then (if lj=1 then (xi-b)^3 else 0)-(if lj=3 then (xi-d)^3 else 0)
  else if li=2 then (if lj=3 then (xi-d)^3 else 0)-(if lj=1 then (xi-b)^3 else 0)
  else 0

theorem quarter_cubic_edge_split (li lj : Fin 4) (xi xj b d : ℝ)
    (hi1 : li=1 → xi=b) (hi3 : li=3 → xi=d)
    (hj1 : lj=1 → xj=b) (hj3 : lj=3 → xj=d) :
    -QuarterSupport.pairSin li lj*(xi-xj)^3=
      quarterCubicSide li lj xi b d+quarterCubicSide lj li xj b d := by
  fin_cases li <;> fin_cases lj <;>
    simp_all +decide [quarterCubicSide,QuarterSupport.pairSin,
      QuarterSupport.quarterSin,QuarterSupport.quarterCos] <;> ring

theorem cubic_eq_half_ordered_sum {n : ℕ} (G : Graph n) (θ v : Phase n) :
    cubicForm G θ v = (1/2 : ℝ)*∑ i, ∑ j,
      edge G i j*(-Real.sin (θ i-θ j)*(v i-v j)^3) := by
  classical
  let f := fun i j : Fin n => if i<j ∧ G.Adj i j then
    -Real.sin (θ i-θ j)*(v i-v j)^3 else (0 : ℝ)
  have hterm (i j : Fin n) : edge G i j*(-Real.sin (θ i-θ j)*(v i-v j)^3)=
      f i j+f j i := by
    by_cases ha : G.Adj i j
    · have hab : i≠j := G.ne_of_adj ha
      rcases lt_or_gt_of_ne hab with hij | hji
      · simp [edge,f,ha,hij,not_lt_of_ge (le_of_lt hij)]
      · have hc : Real.sin (θ i-θ j)=-Real.sin (θ j-θ i) := by
          rw [show θ i-θ j=-(θ j-θ i) by ring,Real.sin_neg]
        have hv : (v i-v j)^3=-(v j-v i)^3 := by ring
        simp [edge,f,ha,G.adj_symm ha,hji,not_lt_of_ge (le_of_lt hji),hc,hv]
    · have hb : ¬G.Adj j i := by simpa only [G.adj_comm] using ha
      simp [edge,f,ha,hb]
  simp_rw [hterm,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j : Fin n => f j i)]
  have he : cubicForm G θ v=∑ i,∑ j,f i j := by rfl
  rw [he]
  ring

theorem cubic_eq_even_rows {n : ℕ} (G : Graph n) (θ v : Phase n)
    (label : Fin n → Fin 4) (b d : ℝ)
    (hsin : ∀ i j, Real.sin (θ i-θ j)=QuarterSupport.pairSin (label i) (label j))
    (hv1 : ∀ i, label i=1 → v i=b) (hv3 : ∀ i, label i=3 → v i=d) :
    cubicForm G θ v=∑ i,∑ j,edge G i j*
      quarterCubicSide (label i) (label j) (v i) b d := by
  rw [cubic_eq_half_ordered_sum]
  have hterm (i j : Fin n) : edge G i j*(-Real.sin (θ i-θ j)*(v i-v j)^3)=
      edge G i j*quarterCubicSide (label i) (label j) (v i) b d+
      edge G j i*quarterCubicSide (label j) (label i) (v j) b d := by
    rw [hsin,quarter_cubic_edge_split _ _ _ _ _ _ (hv1 i) (hv3 i) (hv1 j) (hv3 j),
      edge_symm G j i]
    ring
  simp_rw [hterm,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j =>
    edge G j i*quarterCubicSide (label j) (label i) (v j) b d)]
  ring

theorem cubic_even_row_flow {n : ℕ} (G : Graph n) (θ v : Phase n)
    (label : Fin n → Fin 4) (b d : ℝ)
    (hsin : ∀ i j, Real.sin (θ i-θ j)=QuarterSupport.pairSin (label i) (label j))
    (hforce : ∀ i, (∑ j,edge G i j*Real.sin (θ i-θ j))=0) (i : Fin n) :
    (∑ j,edge G i j*quarterCubicSide (label i) (label j) (v i) b d)=
      weightedQuarterFlow G label 0 1 i*((v i-b)^3-(v i-d)^3)-
      weightedQuarterFlow G label 2 1 i*((v i-b)^3-(v i-d)^3) := by
  have hh := sum_mainWeight_mul G Finset.univ label i
    (fun l => quarterCubicSide (label i) l (v i) b d)
  rw [← hh]
  have hflow := quarter_flow_balance G θ label hsin hforce i (label i) rfl
  generalize hl : label i=l at hflow ⊢
  fin_cases l
  · change mainWeight G Finset.univ label i 1=mainWeight G Finset.univ label i 3 at hflow
    simp +decide [quarterCubicSide,weightedQuarterFlow,hl,Fin.sum_univ_succ]
    rw [← hflow]
    ring
  · simp +decide [quarterCubicSide,weightedQuarterFlow,hl,Fin.sum_univ_succ]
  · change mainWeight G Finset.univ label i 3=mainWeight G Finset.univ label i 1 at hflow
    simp +decide [quarterCubicSide,weightedQuarterFlow,hl,Fin.sum_univ_succ]
    rw [hflow]
    ring
  · simp +decide [quarterCubicSide,weightedQuarterFlow,hl,Fin.sum_univ_succ]

/-- The cubic normal form is exactly the physical third directional derivative
on an exact-quarter stationary graph whenever the two odd quarters are constant.
No assumption of componentwise constant profiles on the even quarters is made. -/
theorem physical_quarter_cubic_normal_form {n : ℕ} (G : Graph n) (θ v : Phase n)
    (label : Fin n → Fin 4) (b d : ℝ)
    (hsin : ∀ i j, Real.sin (θ i-θ j)=QuarterSupport.pairSin (label i) (label j))
    (hforce : ∀ i, (∑ j,edge G i j*Real.sin (θ i-θ j))=0)
    (hv1 : ∀ i, label i=1 → v i=b) (hv3 : ∀ i, label i=3 → v i=d) :
    cubicForm G θ v=6*cubicNormal (weightedQuarterFlow G label 0 1)
      (weightedQuarterFlow G label 2 1) (d-b)
      (fun i => v i-(b+d)/2) (fun i => v i-(b+d)/2) := by
  rw [cubic_eq_even_rows G θ v label b d hsin hv1 hv3]
  simp_rw [cubic_even_row_flow G θ v label b d hsin hforce]
  rw [Finset.sum_sub_distrib]
  exact balanced_cubic_factorization _ _ v v b d
    (even_quarter_total_flow_balance G θ label hsin hforce)

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.quarter_flow_balance
#print axioms KuramotoCore.QuarterKernel.physical_quarter_cubic_normal_form
