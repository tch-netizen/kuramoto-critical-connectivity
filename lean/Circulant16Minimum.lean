import Circulant16Hessian
import Cyclic16Certificate
import HessianSufficiency

open scoped BigOperators

namespace KuramotoCore.Circulant16

/-- An exact grounded physical Hessian bound for the actual 160-vertex graph. -/
theorem graph_grounded_hessian_gap (v : Phase 160) (hv : v (labels (0,0)) = 0) :
    (1/10000 : ℝ) * (∑ i : Fin 160, (v i)^2) ≤ hessianForm graph phase v := by
  let w : Vertex → ℝ := fun p => v (labels p)
  have hmean : (1/1000 : ℝ) *
      (∑ a : Fin 16, (FiberHessian.mean w a - FiberHessian.mean w 0)^2) ≤
      FiberHessian.meanForm c1 c2 c3 (FiberHessian.mean w) :=
    cyclicQuotientForm_coercive c1 c2 c3 (FiberHessian.mean w)
      c1_lower c2_lower c3_bounds.1 c3_bounds.2
  have hg := FiberHessian.grounded_coercivity c1 c2 c3 w
    c1_pos.le c2_pos.le c3_pos.le hv hmean
  have hsum : FiberHessian.squareSum w = ∑ i : Fin 160, (v i)^2 := by
    exact Equiv.sum_comp labels (fun i => (v i)^2)
  rw [hsum] at hg
  rw [hessian_eq_fiber_form]
  exact hg

/-- This is a local minimum in the topology specified by the frozen core. -/
theorem phase_isLocalMinimum : IsLocalMinimum graph phase := by
  apply HessianSufficiency.localMinimum_of_grounded_hessian_gap
    graph phase (labels (0,0)) (1/10000) (by norm_num)
  · exact graph_stationarity
  · exact graph_grounded_hessian_gap

theorem nonsynchronous_localMinimum_exists_107_159 :
    NonsynchronousLocalMinimumExists (107/159 : ℝ) := by
  refine ⟨160, by norm_num, graph, ?_, phase, phase_isLocalMinimum, phase_notSynchronous⟩
  exact graph_connectivity.ge

theorem nonsynchronous_localMinimum_exists_067 :
    NonsynchronousLocalMinimumExists (67/100 : ℝ) := by
  exact ⟨160, by norm_num, graph, graph_connectivity_gt_067.le,
    phase, phase_isLocalMinimum, phase_notSynchronous⟩

#print axioms graph_grounded_hessian_gap
#print axioms phase_isLocalMinimum
#print axioms nonsynchronous_localMinimum_exists_107_159
#print axioms nonsynchronous_localMinimum_exists_067

end KuramotoCore.Circulant16
