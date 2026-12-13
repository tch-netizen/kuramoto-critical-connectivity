import QuarterHardResponse

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

theorem nonnegative_matrix_schur_bound {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (r c : ℝ) (hr : 0 ≤ r) (hM : ∀ i j,0 ≤ M i j)
    (hrow : ∀ i,(∑ j,M i j) ≤ r) (hcol : ∀ j,(∑ i,M i j) ≤ c)
    (v : Fin n → ℝ) :
    (∑ i,(∑ j,M i j*v j)^2) ≤ r*c*(∑ j,(v j)^2) := by
  have hpoint (i : Fin m) : (∑ j,M i j*v j)^2 ≤ r*(∑ j,M i j*(v j)^2) := by
    have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
      (r:=fun j => M i j*v j) (f:=fun j => M i j) (g:=fun j => M i j*(v j)^2)
      (fun j _ => hM i j) (fun j _ => mul_nonneg (hM i j) (sq_nonneg (v j)))
      (fun j _ => by ring)
    exact hh.trans (mul_le_mul_of_nonneg_right (hrow i)
      (Finset.sum_nonneg (fun j _ => mul_nonneg (hM i j) (sq_nonneg (v j)))))
  calc
    _ ≤ ∑ i,r*(∑ j,M i j*(v j)^2) := Finset.sum_le_sum (fun i _ => hpoint i)
    _ = r*(∑ j,(∑ i,M i j)*(v j)^2) := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ r*(∑ j,c*(v j)^2) := by
      apply mul_le_mul_of_nonneg_left _ hr
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg (v j))
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- On a mean-zero input, adjacency equals minus missing adjacency. The exact
row/column bound retains the actual finite bipartite operator and requires no
regularity, eigenvector ansatz, or finite phase-support reduction. -/
theorem centered_bipartite_complement_bound {m n : ℕ} (W : Fin m → Fin n → ℝ)
    (r c : ℝ) (hr : 0 ≤ r) (hW : ∀ i j,W i j ≤ 1)
    (hrow : ∀ (i : Fin m), (∑ j : Fin n, (1 - W i j)) ≤ r)
    (hcol : ∀ (j : Fin n), (∑ i : Fin m, (1 - W i j)) ≤ c)
    (v : Fin n → ℝ) (hmean : (∑ j,v j)=0) :
    (∑ i,(∑ j,W i j*v j)^2) ≤ r*c*(∑ j,(v j)^2) := by
  have hid (i : Fin m) : (∑ j,W i j*v j)= -(∑ j,(1-W i j)*v j) := by
    have ht (j : Fin n) : W i j*v j=v j-(1-W i j)*v j := by ring
    simp_rw [ht,Finset.sum_sub_distrib]
    rw [hmean]
    ring
  simp_rw [hid,neg_sq]
  exact nonnegative_matrix_schur_bound (fun i j => 1-W i j) r c hr
    (fun i j => sub_nonneg.mpr (hW i j)) hrow hcol v

theorem centered_bipartite_degree_bound {m n : ℕ} (W : Fin m → Fin n → ℝ)
    (a b : ℝ) (ha : a ≤ n) (hW : ∀ i j,W i j ≤ 1)
    (hrow : ∀ i,a ≤ ∑ j,W i j) (hcol : ∀ j,b ≤ ∑ i,W i j)
    (v : Fin n → ℝ) (hmean : (∑ j,v j)=0) :
    (∑ i,(∑ j,W i j*v j)^2) ≤ ((n : ℝ)-a)*((m : ℝ)-b)*(∑ j,(v j)^2) := by
  apply centered_bipartite_complement_bound W ((n : ℝ)-a) ((m : ℝ)-b)
    (sub_nonneg.mpr ha) hW _ _ v hmean
  · intro i
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one]
    linarith only [hrow i]
  · intro j
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one]
    linarith only [hcol j]

theorem weightedDirichlet_mono {n : ℕ} (L M : Fin n → Fin n → ℝ)
    (hLM : ∀ i j,L i j ≤ M i j) (v : Fin n → ℝ) :
    weightedDirichlet L v ≤ weightedDirichlet M v := by
  unfold weightedDirichlet
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_right (hLM i j) (sq_nonneg (v i-v j))

/-- Enlarging the hard form and its diagonal budget preserves a necessary joint
PSD test. This is an outer relaxation, not a construction of a stationary graph. -/
theorem joint_psd_relaxation {n : ℕ} (L M : Fin n → Fin n → ℝ)
    (coupling : Fin n → ℝ) (dL dM : ℝ)
    (hform : ∀ v,weightedDirichlet L v ≤ weightedDirichlet M v) (hd : dL ≤ dM)
    (hPSD : ∀ v,0 ≤ dL+2*(∑ i,coupling i*v i)+weightedDirichlet L v) :
    ∀ v,0 ≤ dM+2*(∑ i,coupling i*v i)+weightedDirichlet M v := by
  intro v
  linarith only [hPSD v,hform v,hd]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.centered_bipartite_degree_bound
#print axioms KuramotoCore.QuarterKernel.joint_psd_relaxation
