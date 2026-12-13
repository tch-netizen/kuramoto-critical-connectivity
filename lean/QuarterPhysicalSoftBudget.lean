import QuarterSoftDiagonal

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

open Round12.TinyTrial

theorem four_adjacent_quotient_identity (C : Fin 4 → Fin 4 → ℝ)
    (hC : ∀ l k,C l k=C k l) :
    (1/2 : ℝ)*(∑ l,∑ k,if adjacent l k then C l k else 0)=
      C 0 1+C 1 2+C 2 3+C 3 0 := by
  simp only [fin4_quotient_sum]
  norm_num [adjacent,show ((3 : Fin 4) : ℕ)=3 from rfl]
  rw [hC 1 0,hC 2 1,hC 3 2,hC 3 0]
  ring

theorem adjacentCurvatureSum_eq_blocks {n : ℕ} (G : Graph n) (θ : Phase n)
    (j : Fin n → Fin 4) :
    adjacentCurvatureSum G θ j=quarterCurvature G θ j 0 1+quarterCurvature G θ j 1 2+
      quarterCurvature G θ j 2 3+quarterCurvature G θ j 3 0 := by
  unfold adjacentCurvatureSum
  rw [quarter_grouped_pair_sum j (fun l k a b =>
    if adjacent l k then edge G a b*Real.cos (θ a-θ b) else 0)]
  have he (l k : Fin 4) :
      (∑ a ∈ quarterSet j l,∑ b ∈ quarterSet j k,
        if adjacent l k then edge G a b*Real.cos (θ a-θ b) else 0)=
      if adjacent l k then quarterCurvature G θ j l k else 0 := by
    by_cases hh : adjacent l k <;> simp [hh,quarterCurvature]
  simp_rw [he]
  exact four_adjacent_quotient_identity _ (quarterCurvature_symm G θ j)

theorem cosine_soft_hessian_identity {n : ℕ} (G : Graph n) (θ : Phase n)
    (j : Fin n → Fin 4) :
    hessianForm G θ (fun a => QuarterSupport.quarterCos (j a))=
      adjacentCurvatureSum G θ j+4*quarterCurvature G θ j 0 2 := by
  rw [hessian_quarter_quotient,four_quotient_identity _ (quarterCurvature_symm G θ j),
    adjacentCurvatureSum_eq_blocks]
  change fourCycleForm _ _ _ _ 1 0 (-1) 0+
    quarterCurvature G θ j 0 2*(1-(-1))^2+quarterCurvature G θ j 1 3*(0-0)^2=_
  norm_num [fourCycleForm]
  ring

theorem sine_soft_hessian_identity {n : ℕ} (G : Graph n) (θ : Phase n)
    (j : Fin n → Fin 4) :
    hessianForm G θ (fun a => QuarterSupport.quarterSin (j a))=
      adjacentCurvatureSum G θ j+4*quarterCurvature G θ j 1 3 := by
  rw [hessian_quarter_quotient,four_quotient_identity _ (quarterCurvature_symm G θ j),
    adjacentCurvatureSum_eq_blocks]
  change fourCycleForm _ _ _ _ 0 1 0 (-1)+
    quarterCurvature G θ j 0 2*(0-0)^2+quarterCurvature G θ j 1 3*(1-(-1))^2=_
  norm_num [fourCycleForm]
  ring

/-- Each actual soft diagonal is bounded by the same finite physical
within-quarter energy, with a controlled positive-width error. -/
theorem physical_two_soft_diagonals_upper {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0≤ε) (hsmall : ε≤1/50) (hu : ∀ a,|u a|≤ε) :
    hessianForm G θ (fun a => QuarterSupport.quarterCos (j a))≤
      samePhaseDirichlet G j u+2*ε*(n : ℝ)*variance Finset.univ u ∧
    hessianForm G θ (fun a => QuarterSupport.quarterSin (j a))≤
      samePhaseDirichlet G j u+2*ε*(n : ℝ)*variance Finset.univ u := by
  have hdiag := physical_soft_diagonal_upper G h α j m u hθ ε hε
    (by linarith only [hsmall]) hu
  have h02 := opposite_quarter_curvature_nonpos G θ α j m u hθ (fun a => (hu a).trans hsmall) 0
  have h13 := opposite_quarter_curvature_nonpos G θ α j m u hθ (fun a => (hu a).trans hsmall) 1
  change quarterCurvature G θ j 0 2≤0 at h02
  change quarterCurvature G θ j 1 3≤0 at h13
  rw [cosine_soft_hessian_identity,sine_soft_hessian_identity]
  constructor <;> linarith only [hdiag,h02,h13]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.physical_two_soft_diagonals_upper
