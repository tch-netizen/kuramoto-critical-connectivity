import AnalyticOrbit
import AnalyticSecants
import GraphDichotomy

open Set Filter Topology MeasureTheory
namespace Dynamics.Quarter

/-- The only external hypotheses here are the two general gradient theorems.
We use Lipschitz continuity of the inverse time maps to pull back null sets. -/
theorem graph_sync {n : ℕ} (hL : Cited.Lojasiewicz) (hK : Cited.LimitingSecants)
    {G : Graph n} (hn : 0 < n) (hc : G.Connected) (hflat : FlatOnlyFourth G) :
    GlobalSync G := by
  let μ := (Measure.addHaar : Measure (H n))
  have hf := graph_flow_velocity G
  have h : μ {x | ¬ SyncLimit (graph_flow G) x} = 0 := by
    refine measure_mono_null ?_ (bad_limits_null μ hc hf (graph_flow_pullbacks G μ)
      (graph_secants hK G) hflat)
    intro x hx
    obtain ⟨p,ht⟩ := graph_converges hL G hn x
    exact ⟨p,ht,fun hs => hx ⟨p,ht,hs⟩⟩
  have hu : ∀ᵐ θ ∂(volume : Measure (Phase n)), SyncLimit (graph_flow G) (centreMap hn θ) := by
    rw [ae_iff]
    exact phase_lift_null hn μ volume h
  unfold GlobalSync
  filter_upwards [hu] with θ hθ
  obtain ⟨p,hl,hp⟩ := liftFlow_sync_of_horizontal hn hθ
  have hY0 := liftFlow_zero hn (graph_flow G) θ
  have hY := liftFlow_ode hn hf θ
  refine ⟨⟨_,hY0,hY⟩,p,hp,?_⟩
  intro X hX
  have he := solution_unique hY hX.2 (hY0.trans hX.1.symm)
  exact hl.congr' ((eventually_ge_atTop (0 : ℝ)).mono (fun _ ht => he ht))

#print axioms graph_sync
end Dynamics.Quarter
