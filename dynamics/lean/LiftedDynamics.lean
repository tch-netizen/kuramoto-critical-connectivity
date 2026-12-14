import GlobalDynamics
import PhaseLift

/-!
# Recovering the Kuramoto trajectory on the full phase space

Remove the initial mean, solve the horizontal system, then add back the
same constant. All equalities are on real phase lifts; the limiting
phases agree modulo two pi, as expressed by Sync.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace Dynamics.Quarter

variable {n : ℕ}

theorem torque_add_common (G : Graph n) (θ : Phase n) (a : ℝ) :
    torque G (θ + fun _ => a) = torque G θ := by
  classical
  funext i
  simp only [torque_apply, Pi.add_apply, add_sub_add_right_eq_sub]

theorem Sync.add_common {p : Phase n} (hp : Sync p) (a : ℝ) :
    Sync (p + fun _ => a) := by
  intro i j
  simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using hp i j

def liftFlow (hn : 0 < n) (f : ChartFlow (H n)) (θ : Phase n) (t : ℝ) : Phase n :=
  L n (f.φ t (centreMap hn θ)) + (fun _ => (∑ i, θ i) / (n : ℝ))

@[simp] theorem liftFlow_zero (hn : 0 < n) (f : ChartFlow (H n)) (θ : Phase n) :
    liftFlow hn f θ 0 = θ := by
  rw [liftFlow, f.init, L_centreMap]
  funext i
  simp only [centre, Pi.add_apply, sub_add_cancel]

/-- The lifted path solves the full Kuramoto ODE with the original sign
and no averaging factor. -/
theorem liftFlow_ode (hn : 0 < n) {G : Graph n} {f : ChartFlow (H n)}
    (hf : f.F = torqueField G 0) (θ : Phase n) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (liftFlow hn f θ) (torque G (liftFlow hn f θ t)) t := by
  have h : HasDerivAt (fun s => L n (f.φ s (centreMap hn θ)))
      (L n (f.F (f.φ t (centreMap hn θ)))) t :=
    (L n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (f.ode (centreMap hn θ) t ht)
  rw [hf, L_torqueField, zero_add] at h
  rw [liftFlow, torque_add_common]
  exact h.add_const (fun _ => (∑ i, θ i) / (n : ℝ))

theorem liftFlow_sync_of_horizontal (hn : 0 < n) {f : ChartFlow (H n)} {θ : Phase n}
    (h : SyncLimit f (centreMap hn θ)) :
    ∃ p : Phase n, Tendsto (liftFlow hn f θ) atTop (𝓝 p) ∧ Sync p := by
  obtain ⟨p, hp, hs⟩ := h
  let a := (∑ i, θ i) / (n : ℝ)
  have hl := ((L n).continuous_of_finiteDimensional.tendsto p).comp hp
  exact ⟨L n p + fun _ => a, hl.add (tendsto_const_nhds (x := (fun _ => a : Phase n))),
    hs.add_common a⟩

variable (hn : 0 < n)
  (μ : Measure (H n)) [μ.IsAddHaarMeasure]
  (ν : Measure (Phase n)) [ν.IsAddHaarMeasure]

include hn μ in
theorem liftFlow_sync_ae {G : Graph n} {f : ChartFlow (H n)}
    (hc : G.Connected) (hf : f.F = torqueField G 0)
    (law : ∀ s t x, f.φ s (f.φ t x) = f.φ (s+t) x)
    (diff : ∀ t, Differentiable ℝ (f.φ t))
    (conv : ∀ x, ∃ p, Tendsto (fun t => f.φ t x) atTop (𝓝 p))
    (hs : SquareSecants G f) (hflat : FlatOnlyFourth G) :
    ∀ᵐ θ ∂ν, ∃ p : Phase n, Tendsto (liftFlow hn f θ) atTop (𝓝 p) ∧ Sync p := by
  have h := sync_ae μ hc hf law diff conv hs hflat
  rw [ae_iff] at h
  have hu : ∀ᵐ θ ∂ν, SyncLimit f (centreMap hn θ) := by
    rw [ae_iff]
    exact phase_lift_null hn μ ν h
  exact hu.mono (fun _ hθ => liftFlow_sync_of_horizontal hn hθ)

include hn μ in
/-- Conditional full-space conclusion. A concrete solution with the given
initial condition and synchronous limiting phase exists for almost every
real phase vector. No horizontal coordinates occur in the conclusion. -/
theorem full_phase_solution_ae {G : Graph n} {f : ChartFlow (H n)}
    (hc : G.Connected) (hf : f.F = torqueField G 0)
    (law : ∀ s t x, f.φ s (f.φ t x) = f.φ (s+t) x)
    (diff : ∀ t, Differentiable ℝ (f.φ t))
    (conv : ∀ x, ∃ p, Tendsto (fun t => f.φ t x) atTop (𝓝 p))
    (hs : SquareSecants G f) (hflat : FlatOnlyFourth G) :
    ∀ᵐ θ ∂ν, ∃ X : ℝ → Phase n, X 0 = θ ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt X (torque G (X t)) t) ∧
      ∃ p : Phase n, Tendsto X atTop (𝓝 p) ∧ Sync p := by
  filter_upwards [liftFlow_sync_ae hn μ ν hc hf law diff conv hs hflat] with θ hθ
  exact ⟨liftFlow hn f θ, liftFlow_zero hn f θ, liftFlow_ode hn hf θ, hθ⟩

#print axioms liftFlow_zero
#print axioms liftFlow_ode
#print axioms liftFlow_sync_ae
#print axioms full_phase_solution_ae
end Dynamics.Quarter
