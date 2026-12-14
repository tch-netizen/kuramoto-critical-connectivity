import SevenLower
import SmoothField

/-! The global ODE construction realizes the strict lower witnesses.
Neither analytic gradient theorem is needed on this side of the threshold. -/

open Filter Topology MeasureTheory

namespace Dynamics.Quarter

/-- Below the algebraic constant, a graph above the requested threshold
has an open set of positive Lebesgue measure on which every solution
converges to a nonsynchronous phase. -/
theorem nonsync_open_basin_mu0 {τ : ℝ} (hτ : τ < KuramotoCore.S7Explicit.mu0) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ G : Graph n, τ ≤ density G ∧ ¬GlobalSync G ∧
      ∃ A : Set (Phase n), IsOpen A ∧ A.Nonempty ∧ 0 < volume A ∧
        ∀ y ∈ A, (∃ X, Solves G y X) ∧
          ∃ p : Phase n, ¬Sync p ∧ ∀ X, Solves G y X → Tendsto X atTop (𝓝 p) := by
  obtain ⟨n,hn,G,hG,hw,h⟩ := lower_open_basin_mu0 hτ
  have hv := graph_flow_velocity G
  obtain ⟨A,ho,ha,hsol⟩ := h (graph_flow G) hv
  exact ⟨n,hn,G,hG,not_sync_of_witness (by omega) ⟨_,hv⟩ hw,
    A,ho,ha,ho.measure_pos volume ha,hsol⟩

theorem not_universalDynamics_lt_mu0 {τ : ℝ} (hτ : τ < KuramotoCore.S7Explicit.mu0) :
    ¬UniversalDynamics τ := by
  obtain ⟨n,hn,G,hG,hfail,_⟩ := nonsync_open_basin_mu0 hτ
  exact fun h => hfail (h n hn G hG)

end Dynamics.Quarter

#print axioms Dynamics.Quarter.nonsync_open_basin_mu0
#print axioms Dynamics.Quarter.not_universalDynamics_lt_mu0
