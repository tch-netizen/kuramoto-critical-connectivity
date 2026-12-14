import ConeCover
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stable limiting directions

A negative radial component of the linearized vector field forces
exponential decay of any trajectory whose secants converge to that
direction. No spectral decomposition or uniformity over directions
is used here.
-/

namespace Dynamics

open Set Filter Topology Asymptotics
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order expansion along a convergent secant. -/
theorem secant_velocity_limit {F : E → E} {A : E →L[ℝ] E}
    (hF0 : F 0 = 0) (hA : HasFDerivAt F A 0)
    {X : ℝ → E} (hx : Tendsto X atTop (𝓝 0)) {e : E}
    (hdir : Tendsto (fun t => secantDir (X t)) atTop (𝓝 e)) :
    Tendsto (fun t => ‖X t‖⁻¹ • F (X t)) atTop (𝓝 (A e)) := by
  have hrem : (fun z => F z - A z) =o[𝓝 (0 : E)] (fun z => z) := by
    simpa only [hF0, sub_zero] using hasFDerivAtFilter_iff_isLittleO.mp hA
  have h₁ : Tendsto (fun t => ‖X t‖⁻¹ • (F (X t) - A (X t))) atTop (𝓝 0) :=
    (hrem.comp_tendsto hx).norm_right.tendsto_inv_smul_nhds_zero
  have h₂ : Tendsto (fun t => A (secantDir (X t))) atTop (𝓝 (A e)) :=
    (A.continuous.tendsto e).comp hdir
  simpa only [secantDir, map_smul, smul_sub, sub_add_cancel, zero_add] using h₁.add h₂

/-- Eventual dissipation of the squared distance. -/
theorem secant_dissipation {F : E → E} {A : E →L[ℝ] E}
    (hF0 : F 0 = 0) (hA : HasFDerivAt F A 0)
    {X : ℝ → E} (hx : Tendsto X atTop (𝓝 0)) {e : E}
    (he : ‖e‖ = 1)
    (hdir : Tendsto (fun t => secantDir (X t)) atTop (𝓝 e))
    {a : ℝ} (ha : ⟪e,A e⟫_ℝ < a) :
    ∀ᶠ t in atTop, ⟪X t,F (X t)⟫_ℝ < a * ‖X t‖^2 := by
  have hv := secant_velocity_limit hF0 hA hx hdir
  have hneg : ∀ᶠ t in atTop, ⟪secantDir (X t), ‖X t‖⁻¹ • F (X t)⟫_ℝ < a :=
    (hdir.inner (𝕜 := ℝ) hv).eventually (gt_mem_nhds ha)
  have he' : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  filter_upwards [hneg, hdir.eventually (isOpen_ne.mem_nhds he')] with t ht hne
  have hp : 0 < ‖X t‖ := by
    refine norm_pos_iff.mpr fun h => hne ?_
    simp [h, secantDir]
  rw [secantDir, real_inner_smul_left, real_inner_smul_right,
    inv_mul_lt_iff₀ hp, inv_mul_lt_iff₀ hp] at ht
  exact ht.trans_eq (by ring)

/-- A scalar integrating factor makes the squared norm eventually
nonincreasing. We keep half the exponential rate to force limit zero. -/
theorem decay_of_dissipation {X V : ℝ → E}
    (hX : ∀ t : ℝ, 0 ≤ t → HasDerivAt X (V t) t)
    {c : ℝ} (hc : 0 < c)
    (hdiss : ∀ᶠ t in atTop, ⟪X t,V t⟫_ℝ < (-2*c) * ‖X t‖^2) :
    Tendsto (fun t : ℝ => Real.exp (c*t) • X t) atTop (𝓝 0) := by
  let g := fun t : ℝ => ‖X t‖^2 * Real.exp (4*c*t)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and hdiss)
  have hderiv (t : ℝ) (ht : t ∈ Ici T) :
      ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt g d t := by
    obtain ⟨ht₀, hd⟩ := hT t ht
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (4*c*s))
        (Real.exp (4*c*t) * (4*c)) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (4*c)).exp
    refine ⟨_, ?_, (hX t ht₀).norm_sq.mul hexp⟩
    calc
      _ = (2 * ⟪X t,V t⟫_ℝ + 4*c*‖X t‖^2) * Real.exp (4*c*t) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hanti : AntitoneOn g (Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici T)
    · exact fun x hx => (hderiv x hx).choose_spec.2.continuousAt.continuousWithinAt
    · exact fun x hx =>
        (hderiv x (interior_subset hx)).choose_spec.2.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d,hd,hxd⟩ := hderiv x (interior_subset hx)
      exact hxd.deriv.trans_le hd
  have hupper : Tendsto (fun t : ℝ => g T * Real.exp ((-2*c)*t)) atTop (𝓝 0) := by
    have hr : Tendsto (fun t : ℝ => (-2*c)*t) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (by linarith : -2*c < 0)).mpr tendsto_id
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp hr).const_mul (g T)
  have hsq : Tendsto (fun t : ℝ => ‖Real.exp (c*t) • X t‖^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · exact Eventually.of_forall fun _ => sq_nonneg _
    · filter_upwards [eventually_ge_atTop T] with t ht
      calc
        ‖Real.exp (c*t) • X t‖^2 = g t * Real.exp ((-2*c)*t) := by
          dsimp only [g]
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
            mul_comm _ (‖X t‖^2), mul_assoc, ← Real.exp_add, sq (Real.exp _),
            ← Real.exp_add]
          congr 2
          ring
        _ ≤ g T * Real.exp ((-2*c)*t) :=
          mul_le_mul_of_nonneg_right (hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)
            (Real.exp_pos _).le
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

theorem stable_decay {F : E → E} {A : E →L[ℝ] E}
    (hF0 : F 0 = 0) (hA : HasFDerivAt F A 0)
    {X : ℝ → E} (hX : ∀ t : ℝ, 0 ≤ t → HasDerivAt X (F (X t)) t)
    (hx : Tendsto X atTop (𝓝 0)) {e : E} (he : ‖e‖ = 1)
    (hdir : Tendsto (fun t => secantDir (X t)) atTop (𝓝 e))
    (hneg : ⟪e,A e⟫_ℝ < 0) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun t : ℝ => Real.exp (c*t) • X t) atTop (𝓝 0) := by
  let c := -⟪e,A e⟫_ℝ / 4
  have hc : 0 < c := by dsimp [c]; linarith
  refine ⟨c, hc, decay_of_dissipation (V := fun t => F (X t)) hX hc ?_⟩
  exact secant_dissipation hF0 hA hx he hdir (by dsimp [c]; linarith)

#print axioms secant_velocity_limit
#print axioms secant_dissipation
#print axioms decay_of_dissipation
#print axioms stable_decay

end Dynamics
