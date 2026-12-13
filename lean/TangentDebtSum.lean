import TangentDebtDefs

open scoped BigOperators
noncomputable section

namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

theorem missPair_weighted (M : ℝ) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (f : Phase n) (p : Fin 4) :
    av M (group B j p) (fun i => av M (group B j (p+1))
      (fun v=>(1-closedEdge G i v)*(f i+f v))) =
    av M (group B j p) (fun i=>miss M G B j i (j i+1)*f i) +
    av M (group B j (p+1)) (fun i=>miss M G B j i (j i+3)*f i) := by
  simp only [mul_add,av_add]
  congr 1
  · apply av_congr
    intro i hi
    rw [(Finset.mem_filter.mp hi).2,av_mul]
    rfl
  · rw [av_swap M _ _ (fun i v => (1-closedEdge G i v)*f v)]
    apply av_congr
    intro i hi
    rw [(Finset.mem_filter.mp hi).2,add_assoc,show (1:Fin 4)+3=0 by decide,add_zero,av_mul]
    unfold miss
    congr 1
    exact av_congr (fun v _=>by rw [closedEdge_symm G v i])

/-- Every missing adjacent incidence contributes exactly once at each endpoint. -/
theorem missRow_weighted (M : ℝ) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (f : Phase n) :
    (∑p,av M (group B j p) (fun i => av M (group B j (p+1))
      (fun v=>(1-closedEdge G i v)*(f i+f v)))) =
    av M B (fun i=>missRow M G B j i*f i) := by
  simp_rw [missPair_weighted]
  rw [Finset.sum_add_distrib]
  have he := Equiv.sum_comp (Equiv.addRight (1:Fin 4))
    (fun p => av M (group B j p) (fun i=>miss M G B j i (j i+3)*f i))
  simp only [Equiv.coe_addRight] at he
  rw [he,av_groups,av_groups]
  simp only [missRow,add_mul,av_add]

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.missRow_weighted
