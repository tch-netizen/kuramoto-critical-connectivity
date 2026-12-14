import QuarterBridge
import QuarterNeutral
import StableDecay
import ShiftCover

/-! The nontrivial dynamical result, with its analytic input explicit.
The analytic input is an explicit hypothesis. -/

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace ChartFlow

/-- The secant-limit input (Kurdyka, Mostowski and Parusiński, Theorem 7.1)
at just one point, in translated coordinates. -/
def HasSecants (f : ChartFlow E) : Prop :=
  ∀ x : E, x ≠ 0 → Tendsto (fun t => f.φ t x) atTop (𝓝 0) →
    ∃ e : E, ‖e‖ = 1 ∧ Tendsto (fun t => secantDir (f.φ t x)) atTop (𝓝 e)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : ChartFlow E) (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]

theorem degenerate_basin_null (hp : NullPullbacks μ f.φ)
    (hz : f.F 0 = 0) (ha : ∀ v, ⟪v,f.J 0 v⟫_ℝ ≤ 0)
    (hk : ∃ u : E, u ≠ 0 ∧ f.J 0 u = 0) (ht : f.KernelTest)
    (hs : f.HasSecants) :
    μ {x | Tendsto (fun t => f.φ t x) atTop (𝓝 0)} = 0 := by
  have hu : μ ({0} : Set E) = 0 := by
    obtain ⟨u,hu,_⟩ := hk
    refine cone_null μ (P := fun z => z = 0) u isClosed_singleton ?_ ?_
    · rintro x hx y hy
      rw [show x = 0 from hx, show y = 0 from hy, sub_self]
    · intro t h
      exact (smul_eq_zero.mp h).resolve_right hu
  have hn := measure_union_null hu
    (measure_union_null (f.kernel_basin_null μ hp ha ht) (f.fast_basin_null μ hp hk))
  refine measure_mono_null ?_ hn
  intro x hx
  by_cases h : x = 0
  · exact Or.inl h
  obtain ⟨e,he,hd⟩ := hs x h hx
  rcases (ha e).eq_or_lt with h₁|h₁
  · exact Or.inr (Or.inl ⟨hx,e,⟨he,nonpos_form_kernel _ (f.symm 0) ha h₁⟩,hd⟩)
  · exact Or.inr (Or.inr ⟨hx, stable_decay hz (f.dF 0) (f.ode x) hx he hd h₁⟩)

end ChartFlow

namespace Quarter

variable {n : ℕ} {f : ChartFlow E} {G : Graph n} {θ : Phase n} {L : E →ₗ[ℝ] Phase n}

theorem Realizes.neutral (q : Realizes f G θ L) (hsq : Square θ)
    (hpos : ∀ v, 0 ≤ second G θ v) (hns : ∃ i j, Real.cos (θ i - θ j) ≠ 1) :
    ∃ u : E, u ≠ 0 ∧ f.J 0 u = 0 := by
  obtain ⟨v,hs,hv,hh⟩ := Quarter.neutral hsq hpos hns
  obtain ⟨u,rfl⟩ := q.onto v hs
  refine ⟨u,fun hu => hv (hu ▸ map_zero L),nonpos_form_kernel _ (f.symm 0) (q.nonpos hpos) ?_⟩
  rw [q.second_eq,map_zero,add_zero,hh,neg_zero]

theorem Realizes.unstable_of_not_pos (q : Realizes f G θ L)
    (h : ¬∀ v, 0 ≤ second G θ v) : (0:E) ∈ f.Unstable := by
  push_neg at h
  obtain ⟨v,hv⟩ := h
  have hn : 0 < n := by
    by_contra! h
    have hem : edges G = ∅ := by
      ext p
      exact False.elim ((Nat.not_lt_of_ge h) (Nat.zero_lt_of_lt p.1.isLt))
    simp [second,hem] at hv
  obtain ⟨u,hu⟩ := q.onto _ (centre_sum v hn)
  refine ⟨u,?_⟩
  rw [q.second_eq,map_zero,add_zero,hu]
  simpa only [second,d_centre,neg_pos] using hv

/-- No minimum degree hypothesis, no restriction on the number of components
inside any of the four corners. The flow is expressed about the endpoint. -/
theorem Realizes.square_basin_null [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (q : Realizes f G θ L) (hc : G.Connected) (hsq : Square θ)
    (hstat : ∀ i, torque G θ i = 0) (hns : ∃ i j, Real.cos (θ i - θ j) ≠ 1)
    (hp : NullPullbacks μ f.φ) (hs : f.HasSecants) :
    μ {x | Tendsto (fun t => f.φ t x) atTop (𝓝 0)} = 0 := by
  by_cases hpos : ∀ v, 0 ≤ second G θ v
  · exact f.degenerate_basin_null μ hp (q.stationary hstat) (q.nonpos hpos)
      (q.neutral hsq hpos hns) (q.kernel_test hc hsq hstat hpos) hs
  · refine measure_mono_null ?_ (f.unstable_basin_null μ hp)
    intro x hx
    exact ⟨0,q.unstable_of_not_pos hpos,hx⟩

#print axioms ChartFlow.degenerate_basin_null
#print axioms Realizes.square_basin_null
end Quarter
end Dynamics
