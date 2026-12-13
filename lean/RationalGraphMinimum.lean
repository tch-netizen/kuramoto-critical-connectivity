import RationalGraphHessian

open scoped BigOperators

namespace KuramotoCore.RationalGraph

variable {n D : ℕ}

theorem phase_isLocalMinimum_of_fiber_gap [NeZero D]
    (a : Fin n → ℕ) (K : Fin n → Fin n → ℕ)
    (hK : ∀ i j, K i j=K j i) (hK0 : ∀ i, K i i=0) (hKD : ∀ i j, K i j≤D)
    (θ : Phase n)
    (hstat : ∀ i, (∑ j, ((K i j:ℝ)/(D:ℝ))*(Fintype.card (Fiber a D j):ℝ)*
      Real.sin (θ i-θ j))=0)
    (i0 : Fin n) (b0 : Fiber a D i0) (κ : ℝ) (hκ : 0<κ)
    (hgap : ∀ u : ∀ i, Fiber a D i → ℝ, u i0 b0=0 →
      κ*(∑ i, ∑ x, (u i x)^2) ≤
        Biregular.fiberForm (weight a D K) (fun i j => Real.cos (θ i-θ j)) u) :
    IsLocalMinimum (graph a D K hK) (phase a D θ) := by
  apply HessianSufficiency.localMinimum_of_grounded_hessian_gap
    (graph a D K hK) (phase a D θ) (labels a D ⟨i0,b0⟩) κ hκ
  · exact graph_stationarity a K hK hKD θ hstat
  · intro v hv
    rw [graph_hessian a K hK hK0]
    have h := hgap (fun i x => v (labels a D ⟨i,x⟩)) hv
    have hs : (∑ i, ∑ x, (v (labels a D ⟨i,x⟩))^2) = ∑ z, (v z)^2 := by
      have he := Equiv.sum_comp (labels a D) (fun z => (v z)^2)
      simpa only [Fintype.sum_sigma] using he
    rwa [hs] at h

end KuramotoCore.RationalGraph

#print axioms KuramotoCore.RationalGraph.phase_isLocalMinimum_of_fiber_gap
