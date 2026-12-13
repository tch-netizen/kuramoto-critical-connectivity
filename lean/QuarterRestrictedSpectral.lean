import QuarterSpectralBudget
import StrayWeights

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

noncomputable def restrictedNormalized {n : ℕ} (S : Finset (Fin n))
    (W : Fin n → Fin n → ℝ) (D : Fin n → ℝ) (i j : Fin n) : ℝ := by
  classical
  exact if i∈S ∧ j∈S then W i j/Real.sqrt (D i*D j) else 0

theorem restricted_frobenius_bound {n : ℕ} (S : Finset (Fin n))
    (W : Fin n → Fin n → ℝ) (D : Fin n → ℝ) (d : ℝ) (hd : 0 < d)
    (hW0 : ∀ i j, 0 ≤ W i j) (hW1 : ∀ i j, W i j ≤ 1)
    (hsym : ∀ i j, W i j=W j i)
    (hD : ∀ i ∈ S, d ≤ D i) (hrow : ∀ i ∈ S, D i=∑ j ∈ S, W i j) :
    (∑ i, ∑ j, (restrictedNormalized S W D i j)^2) ≤ (S.card : ℝ)/d := by
  classical
  have hD0 (i : Fin n) (hi : i∈S) : 0 < D i := lt_of_lt_of_le hd (hD i hi)
  have hpoint (i : Fin n) (hi : i∈S) (j : Fin n) (hj : j∈S) :
      (W i j)^2/(D i*D j) ≤ W i j/(d*D j) := by
    apply (div_le_div_iff₀ (mul_pos (hD0 i hi) (hD0 j hj)) (mul_pos hd (hD0 j hj))).mpr
    have hw2 : (W i j)^2 ≤ W i j := by
      nlinarith only [mul_nonneg (hW0 i j) (sub_nonneg.mpr (hW1 i j))]
    have h1 := mul_le_mul_of_nonneg_right hw2 hd.le
    have h2 := mul_le_mul_of_nonneg_left (hD i hi) (hW0 i j)
    have h3 := mul_le_mul_of_nonneg_right (le_trans h1 h2) (hD0 j hj).le
    nlinarith only [h3]
  have hcol (j : Fin n) (hj : j∈S) : (∑ i ∈ S, W i j)=D j := by
    rw [hrow j hj]
    apply Finset.sum_congr rfl
    intro i hi
    exact hsym i j
  have hrestrict : (∑ i, ∑ j, (restrictedNormalized S W D i j)^2) =
      ∑ i ∈ S, ∑ j ∈ S, (W i j)^2/(D i*D j) := by
    have hs : (∑ i, ∑ j, (restrictedNormalized S W D i j)^2) =
        ∑ i ∈ S, ∑ j ∈ S, (W i j/Real.sqrt (D i*D j))^2 := by
      simp [restrictedNormalized,ite_and,Finset.sum_ite]
    rw [hs]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [div_pow,Real.sq_sqrt (mul_pos (hD0 i hi) (hD0 j hj)).le]
  rw [hrestrict]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, W i j/(d*D j) :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hpoint i hi j hj))
    _ = ∑ j ∈ S, (∑ i ∈ S, W i j)/(d*D j) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_div]
    _ = ∑ _j ∈ S, (1/d : ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hcol j hj]
      field_simp [(hD0 j hj).ne',hd.ne']
      ring
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

theorem restricted_eigenfamily_budget {n k : ℕ} (S : Finset (Fin n))
    (W : Fin n → Fin n → ℝ) (D : Fin n → ℝ) (d β : ℝ) (hd : 0 < d) (hβ : 0 ≤ β)
    (hW0 : ∀ i j, 0 ≤ W i j) (hW1 : ∀ i j, W i j ≤ 1)
    (hsym : ∀ i j, W i j=W j i)
    (hD : ∀ i ∈ S, d ≤ D i) (hrow : ∀ i ∈ S, D i=∑ j ∈ S, W i j)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) (ev : Fin k → ℝ)
    (hv : Orthonormal ℝ v) (hEV : ∀ a, β ≤ ev a)
    (heigen : ∀ a i, (∑ j, restrictedNormalized S W D i j*v a j)=ev a*v a i) :
    (k : ℝ)*β^2*d ≤ (S.card : ℝ) := by
  have hspectral := orthonormal_eigenvalue_square_sum (restrictedNormalized S W D) v ev hv heigen
  have htrace := restricted_frobenius_bound S W D d hd hW0 hW1 hsym hD hrow
  have hcount : (k : ℝ)*β^2 ≤ ∑ a, (ev a)^2 := by
    calc
      _ = ∑ _a : Fin k, β^2 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun a _ => by
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hEV a)) (add_nonneg (hβ.trans (hEV a)) hβ)])
  exact (le_div_iff₀ hd).mp (hcount.trans (hspectral.trans htrace))

noncomputable def closedEdge {n : ℕ} (G : Graph n) (i j : Fin n) : ℝ := by
  classical
  exact if i=j then 1 else Round12.TinyTrial.edge G i j

noncomputable def internalClosedDegree {n : ℕ} (G : Graph n)
    (S : Finset (Fin n)) (i : Fin n) : ℝ := ∑ j ∈ S, closedEdge G i j

theorem closedEdge_nonneg {n : ℕ} (G : Graph n) (i j : Fin n) : 0 ≤ closedEdge G i j := by
  classical
  unfold closedEdge
  split_ifs
  · norm_num
  · exact Round12.TinyTrial.edge_nonneg _ _ _

theorem closedEdge_le_one {n : ℕ} (G : Graph n) (i j : Fin n) : closedEdge G i j ≤ 1 := by
  classical
  unfold closedEdge
  split_ifs
  · exact le_rfl
  · exact Round12.TinyTrial.edge_le_one _ _ _

theorem closedEdge_symm {n : ℕ} (G : Graph n) (i j : Fin n) : closedEdge G i j=closedEdge G j i := by
  classical
  simp only [closedEdge,eq_comm,Round12.TinyTrial.edge_symm G i j]

theorem closedEdge_sum {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (i : Fin n) :
    (∑ j, closedEdge G i j)=(G.degree i : ℝ)+1 := by
  classical
  have hpoint (j : Fin n) : closedEdge G i j=Round12.TinyTrial.edge G i j+
      (if j=i then (1 : ℝ) else 0) := by
    by_cases he : i=j
    · subst j
      simp [closedEdge,Round12.TinyTrial.edge]
    · simp [closedEdge,he,Ne.symm he]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib,Round12.TinyTrial.sum_edge_eq_degree]
  simp

/-- Actual graph degree forces a closed internal-degree floor on any vertex set. -/
theorem internalClosedDegree_lower {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (μ : ℝ)
    (hdegree : ∀ i, μ*(n : ℝ) ≤ (G.degree i : ℝ)+1) (i : Fin n) :
    (S.card : ℝ)+(μ-1)*(n : ℝ) ≤ internalClosedDegree G S i := by
  classical
  have hsplit := Round12.TinyTrial.sum_main_add_outside S (fun j => closedEdge G i j)
  rw [closedEdge_sum] at hsplit
  have hout : (∑ j ∈ Round12.TinyTrial.outside S, closedEdge G i j) ≤
      ((Round12.TinyTrial.outside S).card : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Round12.TinyTrial.outside S, (1 : ℝ) :=
        Finset.sum_le_sum (fun j _ => closedEdge_le_one G i j)
      _ = _ := by simp
  have hcard : ((Round12.TinyTrial.outside S).card : ℝ)+(S.card : ℝ)=(n : ℝ) := by
    have hh := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    have hn : (Round12.TinyTrial.outside S).card+S.card=n := by
      simpa [Round12.TinyTrial.outside] using hh
    exact_mod_cast hn
  unfold internalClosedDegree
  nlinarith only [hdegree i,hsplit,hout,hcard]

/-- Spectral packing for the closed adjacency of an actual induced graph.
The normalization is internal and uses unnormalized vertex counts. -/
theorem physical_induced_eigenfamily_budget {n k : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (μ β : ℝ)
    (hdegree : ∀ i, μ*(n : ℝ) ≤ (G.degree i : ℝ)+1)
    (hd : 0 < (S.card : ℝ)+(μ-1)*(n : ℝ)) (hβ : 0 ≤ β)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) (ev : Fin k → ℝ)
    (hv : Orthonormal ℝ v) (hEV : ∀ a, β ≤ ev a)
    (heigen : ∀ a i, (∑ j, restrictedNormalized S (closedEdge G)
      (internalClosedDegree G S) i j*v a j)=ev a*v a i) :
    (k : ℝ)*β^2*((S.card : ℝ)+(μ-1)*(n : ℝ)) ≤ (S.card : ℝ) := by
  exact restricted_eigenfamily_budget S (closedEdge G) (internalClosedDegree G S)
    ((S.card : ℝ)+(μ-1)*(n : ℝ)) β hd hβ (closedEdge_nonneg G) (closedEdge_le_one G)
    (closedEdge_symm G) (fun i _ => internalClosedDegree_lower G S μ hdegree i)
    (fun _ _ => rfl) v ev hv hEV heigen

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.restricted_eigenfamily_budget
#print axioms KuramotoCore.QuarterKernel.internalClosedDegree_lower
#print axioms KuramotoCore.QuarterKernel.physical_induced_eigenfamily_budget
