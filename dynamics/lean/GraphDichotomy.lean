import GroundedAttractor
import UniqueDynamics

/-!
A graph-level interface for the two directions. Neither graph certificate
is assumed to follow from the local-minimum threshold theorem. The same
signed vector field and the same reference measure occur on both sides.
-/
open Set Filter Topology MeasureTheory
namespace Dynamics.Quarter

variable {n : ℕ}

/-- Standard analytic inputs separated from graph and density assumptions. -/
def AnalyticInputs (G : Graph n) : Prop :=
  ∃ f : ChartFlow (H n), f.F = torqueField G 0 ∧
    (∀ s t x, f.φ s (f.φ t x) = f.φ (s+t) x) ∧
    (∀ t, Differentiable ℝ (f.φ t)) ∧
    (∀ x, ∃ p, Tendsto (fun t => f.φ t x) atTop (𝓝 p)) ∧
    SquareSecants G f

def GlobalSync (G : Graph n) : Prop :=
  ∀ᵐ θ ∂(volume : Measure (Phase n)), (∃ X, Solves G θ X) ∧
    ∃ p : Phase n, Sync p ∧ ∀ X, Solves G θ X → Tendsto X atTop (𝓝 p)

def StrictWitness (G : Graph n) : Prop :=
  ∃ θ, Stationary G θ ∧ GroundedGap G θ ∧ ¬Sync θ

theorem sync_of_flat_only_fourth {G : Graph n} (hn : 0 < n)
    (ha : AnalyticInputs G) (hconn : G.Connected) (hflat : FlatOnlyFourth G) :
    GlobalSync G := by
  obtain ⟨f,hf,law,diff,conv,hs⟩ := ha
  exact all_phase_solutions_ae hn Measure.addHaar volume hconn hf law diff conv hs hflat

/-- A lower witness contradicts synchronization for *every* classical
solution formulation, even if no uniqueness result is used here. -/
theorem not_sync_of_witness {G : Graph n} (hn : 0 < n)
    (hflow : ∃ f : ChartFlow (H n), f.F = torqueField G 0)
    (hw : StrictWitness G) : ¬GlobalSync G := by
  obtain ⟨θ,hz,hg,hns⟩ := hw
  obtain ⟨f,hf⟩ := hflow
  have h := positive_nonsync_basin hn volume hf hz hg hns
  intro hs
  rw [GlobalSync,ae_iff] at hs
  apply h.ne'
  refine measure_mono_null ?_ hs
  rintro y ⟨p,hp,hnp⟩ hy
  obtain ⟨q,hq,h'⟩ := hy.2
  have hsol : Solves G y (liftFlow hn f y) :=
    ⟨liftFlow_zero hn f y,liftFlow_ode hn hf y⟩
  exact hnp ((tendsto_nhds_unique hp (h' _ hsol)).symm ▸ hq)

#print axioms sync_of_flat_only_fourth
#print axioms not_sync_of_witness
end Dynamics.Quarter
