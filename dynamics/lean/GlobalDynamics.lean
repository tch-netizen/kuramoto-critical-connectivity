import AllSquares
import LimitStationary

/-!
Conditional dynamical upper bound, at graph level. FlatOnlyFourth is
the exact statement to be discharged by the static-certificate transfer.
A bare theorem about local minima would not fill this role.
-/
open Set Filter Topology MeasureTheory
namespace Dynamics.Quarter

variable {n : ℕ}

/-- The additional static input, deliberately independent of the dynamics. -/
def FlatOnlyFourth (G : Graph n) : Prop :=
  ∀ θ, Stationary G θ → (∀ v, 0 ≤ second G θ v) → Fourth θ

def SyncLimit (f : ChartFlow (H n)) (x : H n) : Prop :=
  ∃ p : H n, Tendsto (fun t => f.φ t x) atTop (𝓝 p) ∧ Sync (L n p)

theorem endpoint_torque {G : Graph n} {f : ChartFlow (H n)}
    (hf : f.F = torqueField G 0) {x p : H n}
    (ht : Tendsto (fun t => f.φ t x) atTop (𝓝 p)) :
    Stationary G (L n p) := by
  have h := congrArg (L n) (f.stationary_of_tendsto ht)
  rw [hf,L_torqueField,zero_add,map_zero] at h
  exact fun i => congrFun h i

theorem endpoint_alternative {G : Graph n} {f : ChartFlow (H n)}
    (hf : f.F = torqueField G 0) (hflat : FlatOnlyFourth G) {x p : H n}
    (ht : Tendsto (fun t => f.φ t x) atTop (𝓝 p)) :
    Sync (L n p) ∨ p ∈ SquareEndpoints G ∨ p ∈ f.Unstable := by
  by_cases hs : Sync (L n p)
  · exact Or.inl hs
  have hz := endpoint_torque hf ht
  by_cases hpos : ∀ v, 0 ≤ second G (L n p) v
  · exact Or.inr (Or.inl ⟨hflat _ hz hpos,hz,hs⟩)
  · have hu := (realizes_at hf p).unstable_of_not_pos hpos
    obtain ⟨u,hu⟩ := hu
    rw [ChartFlow.atPoint_J,add_zero] at hu
    exact Or.inr (Or.inr ⟨u,hu⟩)

variable (μ : Measure (H n)) [μ.IsAddHaarMeasure]

/-- All convergent orbits except a null set have synchronous endpoints.
This version needs no global convergence input. -/
theorem bad_limits_null {G : Graph n} {f : ChartFlow (H n)} (hc : G.Connected)
    (hf : f.F = torqueField G 0) (hp : NullPullbacks μ f.φ)
    (hs : SquareSecants G f) (hflat : FlatOnlyFourth G) :
    μ {x | ∃ p : H n, Tendsto (fun t => f.φ t x) atTop (𝓝 p) ∧ ¬Sync (L n p)} = 0 := by
  refine measure_mono_null ?_ (measure_union_null (all_squares_null μ hc hf hp hs)
    (f.unstable_basin_null μ hp))
  rintro x ⟨p,ht,hn⟩
  rcases endpoint_alternative hf hflat ht with h|h|h
  · exact (hn h).elim
  · exact Or.inl ⟨p,h,ht⟩
  · exact Or.inr ⟨p,h,ht⟩

/-- The analytic inputs are convergence and the square secant theorem.
The graph-specific transfer input is exactly FlatOnlyFourth. -/
theorem sync_ae {G : Graph n} {f : ChartFlow (H n)}
    (hc : G.Connected) (hf : f.F = torqueField G 0)
    (law : ∀ s t x, f.φ s (f.φ t x) = f.φ (s+t) x)
    (diff : ∀ t, Differentiable ℝ (f.φ t))
    (conv : ∀ x, ∃ p, Tendsto (fun t => f.φ t x) atTop (𝓝 p))
    (hs : SquareSecants G f) (hflat : FlatOnlyFourth G) :
    ∀ᵐ x ∂μ, SyncLimit f x := by
  have hp := nullPullbacks_of_flow μ f.φ f.init law diff
  rw [ae_iff]
  refine measure_mono_null ?_ (bad_limits_null μ hc hf hp hs hflat)
  intro x hx
  obtain ⟨p,ht⟩ := conv x
  exact ⟨p,ht,fun h => hx ⟨p,ht,h⟩⟩

#print axioms bad_limits_null
#print axioms sync_ae
end Dynamics.Quarter
