import QuarterKernel

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

/-- The normalized-adjacency Frobenius bound for a finite weighted graph.
Self-loops are allowed, so closed internal degrees can be used. -/
theorem normalized_frobenius_bound {n : ℕ} (W : Fin n → Fin n → ℝ)
    (D : Fin n → ℝ) (d : ℝ) (hd : 0 < d)
    (hW0 : ∀ i j, 0 ≤ W i j) (hW1 : ∀ i j, W i j ≤ 1)
    (hsym : ∀ i j, W i j=W j i)
    (hD : ∀ i, d ≤ D i) (hrow : ∀ i, D i=∑ j, W i j) :
    (∑ i, ∑ j, (W i j)^2/(D i*D j)) ≤ (n : ℝ)/d := by
  have hD0 (i : Fin n) : 0 < D i := lt_of_lt_of_le hd (hD i)
  have hpoint (i j : Fin n) : (W i j)^2/(D i*D j) ≤ W i j/(d*D j) := by
    apply (div_le_div_iff₀ (mul_pos (hD0 i) (hD0 j)) (mul_pos hd (hD0 j))).mpr
    have hw2 : (W i j)^2 ≤ W i j := by
      nlinarith only [mul_nonneg (hW0 i j) (sub_nonneg.mpr (hW1 i j))]
    have h1 := mul_le_mul_of_nonneg_right hw2 hd.le
    have h2 := mul_le_mul_of_nonneg_left (hD i) (hW0 i j)
    have h3 := mul_le_mul_of_nonneg_right (le_trans h1 h2) (hD0 j).le
    nlinarith only [h3]
  have hcol (j : Fin n) : (∑ i, W i j)=D j := by
    rw [hrow j]
    apply Finset.sum_congr rfl
    intro i hi
    exact hsym i j
  calc
    _ ≤ ∑ i, ∑ j, W i j/(d*D j) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpoint i j))
    _ = ∑ j, (∑ i, W i j)/(d*D j) := by rw [Finset.sum_comm]; simp only [Finset.sum_div]
    _ = ∑ j : Fin n, (1/d : ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hcol j]
      field_simp [(hD0 j).ne',hd.ne']
      ring
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

/-- An explicit gap version of the six-component packing calculation.
The budgets are what the normalized-adjacency Frobenius estimate gives for
eigenvalues at least199/200. The spectral derivation is a separate obligation. -/
theorem six_soft_mode_budget (μ P : ℝ) (K L : ℕ)
    (hμ : (6929/10000 : ℝ) ≤ μ)
    (hPlo : 2*μ-1 ≤ P) (hPhi : P ≤ 2-2*μ)
    (hK : 2 ≤ K) (hL : 2 ≤ L)
    (hbudgetK : (K : ℝ)*(P+μ-1)*(199/200)^2 ≤ P)
    (hbudgetL : (L : ℝ)*(μ-P)*(199/200)^2 ≤ 1-P) : K+L ≤ 6 := by
  have hbaseK : 0 ≤ (P+μ-1)*(199/200)^2 := by
    have hh : 0 ≤ P+μ-1 := by linarith only [hμ,hPlo]
    positivity
  have hbaseL : 0 ≤ (μ-P)*(199/200)^2 := by
    have hh : 0 ≤ μ-P := by linarith only [hμ,hPhi]
    positivity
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

theorem s7_candidate_above_soft_mode_cutoff {q : ℝ}
    (hq : 0 < q) (hz : S7Algebra.polynomial q=0) :
    (6929/10000 : ℝ) ≤ S7Algebra.candidateValue q := by
  have h := (S7Algebra.candidateValue_bounds hq hz).1
  linarith only [h]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.normalized_frobenius_bound
#print axioms KuramotoCore.QuarterKernel.six_soft_mode_budget
#print axioms KuramotoCore.QuarterKernel.s7_candidate_above_soft_mode_cutoff
