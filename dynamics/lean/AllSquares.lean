import SquareBasin
import MeanZero
import CountSquare
import InverseNull
import Recenter
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
The square-equilibrium theorem in the original graph variables, on the
Euclidean mean-zero cover. The only direction-limit input is requested
at nonsynchronous square equilibria. No degree condition is imposed.
-/
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace Dynamics.Quarter

variable {n : ℕ}

def Sync (θ : Phase n) := ∀ i j, Real.cos (θ i - θ j) = 1
def Fourth (θ : Phase n) := ∀ i j, Real.cos (4*(θ i - θ j)) = 1
def Stationary (G : Graph n) (θ : Phase n) := ∀ i, torque G θ i = 0

def SquareEndpoints (G : Graph n) : Set (H n) :=
  {p | Fourth (L n p) ∧ Stationary G (L n p) ∧ ¬Sync (L n p)}

def SquareSecants (G : Graph n) (f : ChartFlow (H n)) : Prop :=
  ∀ p ∈ SquareEndpoints G, (f.atPoint p).HasSecants

theorem countable_endpoints (G : Graph n) : (SquareEndpoints G).Countable :=
  (countable_fourth (L n) (L_injective n) sum_L).mono (fun _ h => h.1)

theorem realizes_at {G : Graph n} {f : ChartFlow (H n)}
    (hf : f.F = torqueField G 0) (p : H n) : Realizes (f.atPoint p) G (L n p) (L n) := by
  apply realizes_of_torque
  intro x i
  rw [ChartFlow.atPoint_F,hf,L_torqueField,zero_add,map_add]

variable (μ : Measure (H n)) [μ.IsAddHaarMeasure]

/-- Union over all non-synchronous square equilibria, including every
integer phase lift. The integration measure can be any additive Haar measure. -/
theorem all_squares_null {G : Graph n} {f : ChartFlow (H n)} (hc : G.Connected)
    (hf : f.F = torqueField G 0) (hp : NullPullbacks μ f.φ)
    (hs : SquareSecants G f) :
    μ {x | ∃ p ∈ SquareEndpoints G, Tendsto (fun t => f.φ t x) atTop (𝓝 p)} = 0 := by
  let A := fun p : H n => {x | Tendsto (fun t => f.φ t x) atTop (𝓝 p)}
  have hn : ∀ p ∈ SquareEndpoints G, μ (A p) = 0 := by
    intro p h
    have hns : ∃ i j, Real.cos (L n p i - L n p j) ≠ 1 := by
      have h' := h.2.2
      unfold Sync at h'
      push_neg at h'
      exact h'
    exact f.null_atPoint μ p ((realizes_at hf p).square_basin_null μ hc
      (square_of_fourth _ h.1) h.2.1 hns (f.nullPullbacks_atPoint μ p hp) (hs p h))
  refine measure_mono_null ?_ ((measure_biUnion_null_iff (countable_endpoints G)).mpr hn)
  rintro x ⟨p,hp',hx⟩
  exact mem_iUnion₂.mpr ⟨p,hp',hx⟩

theorem all_squares_null_of_flow {G : Graph n} {f : ChartFlow (H n)}
    (hc : G.Connected) (hf : f.F = torqueField G 0)
    (law : ∀ s t x, f.φ s (f.φ t x) = f.φ (s+t) x)
    (diff : ∀ t, Differentiable ℝ (f.φ t)) (hs : SquareSecants G f) :
    μ {x | ∃ p ∈ SquareEndpoints G, Tendsto (fun t => f.φ t x) atTop (𝓝 p)} = 0 :=
  all_squares_null μ hc hf (nullPullbacks_of_flow μ f.φ f.init law diff) hs

#print axioms all_squares_null_of_flow
end Dynamics.Quarter
