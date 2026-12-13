import QuarterParentDegree

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

open Round12.TinyTrial

theorem four_mass_lower (X : Fin 4 → ℝ) (N U : ℝ)
    (hsum : (∑ l,X l)=N) (hupper : ∀ l,X l≤U) (l : Fin 4) : N-3*U≤X l := by
  classical
  have he := Finset.sum_erase_add (s:=Finset.univ) (f:=X) (Finset.mem_univ l)
  have hu : (∑ k ∈ Finset.univ.erase l,X k)≤3*U := by
    calc
      _ ≤ ∑ _k ∈ Finset.univ.erase l,U := Finset.sum_le_sum (fun k _ => hupper k)
      _ = _ := by simp
  rw [hsum] at he
  linarith only [he,hu]

theorem physical_quarter_card_lower {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (θ : Phase n) (label : Fin n → Fin 4) (μ : ℝ)
    (hcos : ∀ i j,Real.cos (θ i-θ j)=QuarterSupport.pairCos (label i) (label j))
    (hPSD : ∀ v,0≤hessianForm G θ v) (hsurj : Function.Surjective label)
    (hdegree : ∀ i,μ*(n : ℝ)≤(G.degree i : ℝ)+1)
    (hsum : (∑ l,((quarterSet label l).card : ℝ))=(n : ℝ)) (l : Fin 4) :
    (3*μ-2)*(n : ℝ)≤((quarterSet label l).card : ℝ) := by
  have hh := four_mass_lower (fun l => ((quarterSet label l).card : ℝ))
    (n : ℝ) ((1-μ)*(n : ℝ)) hsum
    (quarter_card_upper G θ label μ hcos hPSD hsurj hdegree) l
  nlinarith only [hh]

/-- At the same9/13 cutoff as the soft-mode packing gate, every adjacent
quarter block has at least5/8 of each opposite-side cardinality in every row.
These are exact-parent hypotheses; a near-quarter error estimate is separate. -/
theorem physical_adjacent_density_five_eighths {n : ℕ} (G : Graph n)
    [DecidableRel G.Adj] (θ : Phase n) (label : Fin n → Fin 4) (μ : ℝ)
    (hμ : 9/13≤μ)
    (hcos : ∀ i j,Real.cos (θ i-θ j)=QuarterSupport.pairCos (label i) (label j))
    (hsin : ∀ i j,Real.sin (θ i-θ j)=QuarterSupport.pairSin (label i) (label j))
    (hPSD : ∀ v,0≤hessianForm G θ v)
    (hforce : ∀ i,(∑ j,edge G i j*Real.sin (θ i-θ j))=0)
    (hsurj : Function.Surjective label)
    (hdegree : ∀ i,μ*(n : ℝ)≤(G.degree i : ℝ)+1) (i : Fin n) :
    (5/8 : ℝ)*((quarterSet label (label i+1)).card : ℝ)≤closedQuarterFlow G label i (label i+1) ∧
    (5/8 : ℝ)*((quarterSet label (label i+3)).card : ℝ)≤closedQuarterFlow G label i (label i+3) := by
  have hd := quarter_degree_row G θ label hcos hsin hPSD hforce i
  have hb := closedQuarterFlow_balance G θ label hsin hforce i
  have hc0 := closedQuarterFlow_le_card G label i (label i)
  have hcap := quarter_card_upper G θ label μ hcos hPSD hsurj hdegree
  have hμn := mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg n : (0 : ℝ)≤_)
  constructor <;> nlinarith only [hd,hb,hc0,hdegree i,hcap (label i),
    hcap (label i+1),hcap (label i+3),hμn]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.physical_adjacent_density_five_eighths
