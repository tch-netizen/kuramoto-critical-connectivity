import PhysicalDualEnvelope

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.PhysicalDual

open Projective

def vertexKernel (η ζ t s : ℝ) : ℝ :=
  1+η*Real.cos (t-s)+ζ*Real.sin (t-s)

/-- The exact capacity envelope of the stationary nonnegative radial field
at one actual vertex. The diagonal contributes the explicit eta correction. -/
theorem localMinimum_vertex_clipped {n : ℕ} (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ)
    (i : Fin n) (η ζ : ℝ) (hη : 0≤η) :
    (G.degree i:ℝ)+1+η≤∑ j,max (vertexKernel η ζ (θ i) (θ j)) 0 := by
  have hf : (∑ j,TinyTrial.edge G i j*Real.sin (θ i-θ j))=0 := by
    simpa only [TinyTrial.edge,ite_mul,one_mul,zero_mul] using
      (localMinimum_vertex_conditions G h i).1
  have hr : 0≤∑ j,TinyTrial.edge G i j*Real.cos (θ i-θ j) := by
    simpa only [TinyTrial.edge,ite_mul,one_mul,zero_mul] using
      (localMinimum_vertex_conditions G h i).2
  have hfc : (∑ j,closedEdge G i j*Real.sin (θ i-θ j))=0 := by
    simp_rw [closedEdge_eq_diag_add,add_mul,Finset.sum_add_distrib]
    simp [hf]
  have hrc : 1≤∑ j,closedEdge G i j*Real.cos (θ i-θ j) := by
    simp_rw [closedEdge_eq_diag_add,add_mul,Finset.sum_add_distrib]
    simpa using hr
  have hid : (∑ j,closedEdge G i j*vertexKernel η ζ (θ i) (θ j))=
      (G.degree i:ℝ)+1+η*(∑ j,closedEdge G i j*Real.cos (θ i-θ j)) := by
    simp only [vertexKernel,mul_add,mul_one,Finset.sum_add_distrib]
    rw [sum_closedEdge_eq_degree]
    have he1 : (∑ j,closedEdge G i j*(η*Real.cos (θ i-θ j)))=
        η*(∑ j,closedEdge G i j*Real.cos (θ i-θ j)) := by
      rw [Finset.mul_sum]
      congr 1
      funext j
      ring
    have he2 : (∑ j,closedEdge G i j*(ζ*Real.sin (θ i-θ j)))=
        ζ*(∑ j,closedEdge G i j*Real.sin (θ i-θ j)) := by
      rw [Finset.mul_sum]
      congr 1
      funext j
      ring
    rw [he1,he2,hfc]
    ring
  have hcap : (∑ j,closedEdge G i j*vertexKernel η ζ (θ i) (θ j))≤
      ∑ j,max (vertexKernel η ζ (θ i) (θ j)) 0 := by
    apply Finset.sum_le_sum
    intro j hj
    exact edge_capacity_majorant _ _ _ (closedEdge_nonneg G i j)
      (closedEdge_le_one G i j) (le_max_right _ _) (le_max_left _ _)
  rw [hid] at hcap
  nlinarith only [hcap,mul_le_mul_of_nonneg_left hrc hη]

/-- Arbitrary nonnegative vertex weights retain supportwise row necessities
without replacing the shared phase measure by an independent pair lift. -/
theorem localMinimum_weighted_vertex_clipped {n : ℕ} (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ)
    (a η ζ : Phase n) (D : ℝ) (ha : ∀ i,0≤a i) (hη : ∀ i,0≤η i)
    (hD : ∀ i,D≤(G.degree i:ℝ)+1) :
    D*(∑ i,a i)+(∑ i,a i*η i)≤
      ∑ i,∑ j,a i*max (vertexKernel (η i) (ζ i) (θ i) (θ j)) 0 := by
  have hh (i : Fin n) := localMinimum_vertex_clipped G h i (η i) (ζ i) (hη i)
  calc
    _ = ∑ i,a i*(D+η i) := by simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]; ring
    _ ≤ ∑ i,a i*(∑ j,max (vertexKernel (η i) (ζ i) (θ i) (θ j)) 0) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (by linarith only [hh i,hD i]) (ha i)
    _ = _ := by simp_rw [Finset.mul_sum]

end KuramotoCore.Round12.PhysicalDual

end

#print axioms KuramotoCore.Round12.PhysicalDual.localMinimum_vertex_clipped
#print axioms KuramotoCore.Round12.PhysicalDual.localMinimum_weighted_vertex_clipped
