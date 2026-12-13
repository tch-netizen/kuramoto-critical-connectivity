import QuarterSupport
import S7Algebra

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

open QuarterSupport

private theorem rank_gap (a b : Fin 4) (h : pairCos a b = -1) :
    0 < (rank 0 a-rank 0 b)^2 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [pairCos,quarterCos,quarterSin,rank] at *

private theorem nonopposite_cos (a b : Fin 4) (h : pairCos a b ≠ -1) :
    pairCos a b = if a=b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [pairCos,quarterCos,quarterSin] at *

/-- An exact quarter-supported PSD physical Hessian permits no opposite edge.
PSD is only a hypothesis here; it is not asserted to imply local minimality. -/
theorem no_opposite_edge {n : ℕ} (G : Graph n) (θ : Phase n)
    (label : Fin n → Fin 4)
    (hcos : ∀ i j, Real.cos (θ i-θ j) = pairCos (label i) (label j))
    (hPSD : ∀ v, 0 ≤ hessianForm G θ v) :
    ∀ i j, G.Adj i j → pairCos (label i) (label j) ≠ -1 := by
  classical
  have hH : hessianForm G θ (fun i => rank 0 (label i)) = 0 :=
    le_antisymm (hessian_rank_nonpos G θ label hcos 0) (hPSD _)
  let f := fun i j : Fin n => if G.Adj i j then
    pairCos (label i) (label j)*(rank 0 (label i)-rank 0 (label j))^2 else 0
  have hf (i j : Fin n) : f i j ≤ 0 := by
    dsimp [f]
    split_ifs
    · exact scalar_hessian_nonpos _ _ _
    · exact le_rfl
  rw [hessian_eq_half_ordered_sum] at hH
  simp only [hcos] at hH
  change (1/2 : ℝ)*(∑ i : Fin n, ∑ j : Fin n, f i j) = 0 at hH
  have hsum : (∑ i : Fin n, ∑ j : Fin n, f i j) = 0 := by linarith only [hH]
  intro i j ha ho
  have hi := (Finset.sum_eq_zero_iff_of_nonpos
    (fun i _ => Finset.sum_nonpos (fun j _ => hf i j))).mp hsum i (Finset.mem_univ i)
  have hij := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hf i j)).mp hi j (Finset.mem_univ j)
  have hg := rank_gap (label i) (label j) ho
  simp only [f,ha,if_true,ho,neg_mul,one_mul] at hij
  linarith only [hij,hg]

/-- At an exact quarter-supported PSD state, zero Hessian vectors are exactly
the functions constant along every present edge inside each quarter group. -/
theorem hessian_zero_iff_internal_edges {n : ℕ} (G : Graph n) (θ : Phase n)
    (label : Fin n → Fin 4)
    (hcos : ∀ i j, Real.cos (θ i-θ j) = pairCos (label i) (label j))
    (hPSD : ∀ v, 0 ≤ hessianForm G θ v) (v : Phase n) :
    hessianForm G θ v = 0 ↔
      ∀ i j, G.Adj i j → label i=label j → v i=v j := by
  classical
  have hn := no_opposite_edge G θ label hcos hPSD
  have hc (i j : Fin n) (ha : G.Adj i j) :
      Real.cos (θ i-θ j) = if label i=label j then 1 else 0 := by
    rw [hcos]
    exact nonopposite_cos _ _ (hn i j ha)
  let f := fun i j : Fin n => if G.Adj i j ∧ label i=label j then (v i-v j)^2 else 0
  have hf (i j : Fin n) : 0 ≤ f i j := by
    dsimp [f]
    split_ifs <;> positivity
  have he : hessianForm G θ v = (1/2 : ℝ)*(∑ i : Fin n, ∑ j : Fin n, f i j) := by
    rw [hessian_eq_half_ordered_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases ha : G.Adj i j
    · simp only [ha,if_true,hc i j ha,f,true_and]
      split_ifs <;> ring
    · simp [ha,f]
  constructor
  · intro hz i j ha hl
    rw [he] at hz
    have hsum : (∑ i : Fin n, ∑ j : Fin n, f i j) = 0 := by linarith only [hz]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => hf i j))).mp hsum i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hf i j)).mp hi j (Finset.mem_univ j)
    simp only [f,ha,hl,and_self,if_true] at hij
    nlinarith only [hij]
  · intro hv
    rw [he]
    have hz (i j : Fin n) : f i j = 0 := by
      dsimp [f]
      split_ifs with ha
      · rw [hv i j ha.1 ha.2]
        ring
      · rfl
    simp only [hz,Finset.sum_const_zero,mul_zero]

/-- Packing consequence for two opposite-pair component budgets. The physical
derivation of these scalar budgets must be supplied separately. -/
theorem six_component_budget (μ P : ℝ) (K L : ℕ)
    (hμ : 9/13 < μ) (hPlo : 2*μ-1 ≤ P) (hPhi : P ≤ 2-2*μ)
    (hK : 2 ≤ K) (hL : 2 ≤ L)
    (hbudgetK : (K : ℝ)*(P+μ-1) ≤ P)
    (hbudgetL : (L : ℝ)*(μ-P) ≤ 1-P) : K+L ≤ 6 := by
  have hbaseK : 0 ≤ P+μ-1 := by linarith only [hμ,hPlo]
  have hbaseL : 0 ≤ μ-P := by linarith only [hμ,hPhi]
  have hK4 : K ≤ 4 := by
    by_contra h
    have hn : 5 ≤ K := by omega
    have hr : (5 : ℝ) ≤ K := by exact_mod_cast hn
    have hm := mul_le_mul_of_nonneg_right hr hbaseK
    nlinarith only [hμ,hPlo,hbudgetK,hm]
  have hL4 : L ≤ 4 := by
    by_contra h
    have hn : 5 ≤ L := by omega
    have hr : (5 : ℝ) ≤ L := by exact_mod_cast hn
    have hm := mul_le_mul_of_nonneg_right hr hbaseL
    nlinarith only [hμ,hPhi,hbudgetL,hm]
  have hs : K ≤ 2 ∨ L ≤ 2 := by
    by_contra h
    have hnK : 3 ≤ K := by omega
    have hnL : 3 ≤ L := by omega
    have hrK : (3 : ℝ) ≤ K := by exact_mod_cast hnK
    have hrL : (3 : ℝ) ≤ L := by exact_mod_cast hnL
    have hmK := mul_le_mul_of_nonneg_right hrK hbaseK
    have hmL := mul_le_mul_of_nonneg_right hrL hbaseL
    nlinarith only [hμ,hbudgetK,hbudgetL,hmK,hmL]
  omega

theorem s7_candidate_above_component_cutoff {q : ℝ}
    (hq : 0 < q) (hz : S7Algebra.polynomial q=0) :
    (9/13 : ℝ) < S7Algebra.candidateValue q := by
  have h := (S7Algebra.candidateValue_bounds hq hz).1
  linarith only [h]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.no_opposite_edge
#print axioms KuramotoCore.QuarterKernel.hessian_zero_iff_internal_edges
#print axioms KuramotoCore.QuarterKernel.six_component_budget
#print axioms KuramotoCore.QuarterKernel.s7_candidate_above_component_cutoff
