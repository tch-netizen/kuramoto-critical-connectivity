import SmoothField
import SmoothCompact
import Convergence

/-! Compact representatives suffice for convergence on the Euclidean lift.
There is no change of representatives along the trajectory in the limit. -/

open Filter Topology
namespace Dynamics.Quarter
variable {n : ℕ}

theorem graph_converges (hL : Cited.Lojasiewicz) (G : Graph n) (hn : 0 < n) :
    ∀ x : H n, ∃ p : H n, Tendsto (fun t => (graph_flow G).φ t x) atTop (𝓝 p) := by
  intro x
  obtain ⟨K,hK,hrep⟩ := compact_representatives G hn
  obtain ⟨_,_,hl,_⟩ := field_bounds G
  refine gradient_converges hL (potential G) (fun z => -(torqueField G 0 z))
    (fun t => (graph_flow G).φ t x) (potential_analytic G) (potential_gradient G)
    hl.continuous.neg ?_ ⟨K, hK, ?_⟩
  · intro t _
    simp only [neg_neg]
    exact graph_flow_ode G x t
  · intro t _
    simp only [norm_neg]
    exact hrep _

#print axioms graph_converges
end Dynamics.Quarter
