import LocalBasin

/-!
# Comparison with an exponential shift

The same local cone argument covers uniform expansion in a bounded ball,
and a potentially contracting cone for a set of fast convergers.
The sign of the shift is unrestricted in the comparison.
-/

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scaling a displacement by the exponential shift implements exactly
the integrating factor for the cone quadratic form. -/
theorem coneL_exp_smul (R : E →L[ℝ] E) (c t : ℝ) (d : E) :
    coneL R (Real.exp (-c * t) • d) = Real.exp (2 * -c * t) * coneL R d := by
  rw [show 2 * -c * t = -c * t + -c * t by ring, Real.exp_add]
  simp only [coneL, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

theorem shift_chord_comparison {s : Set E} (cv : Convex ℝ s)
    {F : E → E} {J : E → E →L[ℝ] E}
    (hJ : ∀ z ∈ s, HasFDerivAt F (J z) z)
    {R : E →L[ℝ] E} (hR : ∀ x y : E, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ)
    (c : ℝ)
    (gap : ∀ z ∈ s, ∀ d : E, 0 < coneL R d → c * coneL R d ≤ ⟪R d, J z d⟫_ℝ)
    {X Y : ℝ → E} {p : E}
    (hx : ∀ t : ℝ, 0 ≤ t → X t ∈ s ∧ HasDerivAt X (F (X t)) t)
    (hy : ∀ t : ℝ, 0 ≤ t → Y t ∈ s ∧ HasDerivAt Y (F (Y t)) t)
    (lx : Tendsto (fun t : ℝ => Real.exp (-c*t) • (X t - p)) atTop (𝓝 0))
    (ly : Tendsto (fun t : ℝ => Real.exp (-c*t) • (Y t - p)) atTop (𝓝 0)) :
    coneL R (X 0 - Y 0) ≤ 0 := by
  let D : ℝ → E := fun t => X t - Y t
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt D (F (X t) - F (Y t)) t :=
    (hx t ht).2.sub (hy t ht).2
  apply cone_nonpos_exp (f := fun t => coneL R (D t))
    (g := fun t => 2 * -c * t) (r := fun _ => -c)
  · exact (coneL_continuous R).comp_continuousOn
      (show ContinuousOn D (Ici 0) from fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  · intro t _
    simpa using (hasDerivAt_id' t).const_mul (2 * -c)
  · intro t ht hpos
    obtain ⟨z,hz,h⟩ := chord_mvt cv hJ (hx t ht.le).1 (hy t ht.le).1 (R (D t))
    have hb : c * coneL R (D t) ≤ ⟪R (D t), F (X t) - F (Y t)⟫_ℝ :=
      (gap z hz (D t) hpos).trans h.ge
    have hr : HasDerivAt (fun a => R (D a)) (R (F (X t) - F (Y t))) t :=
      R.hasFDerivAt.comp_hasDerivAt t (hd t ht.le)
    refine ⟨_, ?_, hr.inner ℝ (hd t ht.le)⟩
    change -(2 * -c) * coneL R (D t) ≤
      ⟪R (D t), F (X t) - F (Y t)⟫_ℝ + ⟪R (F (X t) - F (Y t)), D t⟫_ℝ
    rw [hR (F (X t) - F (Y t)), real_inner_comm (R (D t)) (F (X t) - F (Y t))]
    linarith only [hb]
  · have hl : Tendsto (fun t : ℝ => Real.exp (-c*t) • D t) atTop (𝓝 0) := by
      simpa only [D, ← smul_sub, sub_sub_sub_cancel_right, sub_self] using lx.sub ly
    have hu := ((coneL_continuous R).tendsto 0).comp hl
    simpa only [Function.comp_def, coneL_exp_smul, coneL_zero] using hu

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- A positive cone direction and a lower bound with shift c force
nullity of the family whose exp(-ct)-weighted displacement vanishes. -/
theorem shift_basin_null (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {s : Set E} (cv : Convex ℝ s) {F : E → E} {J : E → E →L[ℝ] E}
    (hJ : ∀ z ∈ s, HasFDerivAt F (J z) z)
    {R : E →L[ℝ] E} (hR : ∀ x y : E, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ)
    {u : E} (hu : 0 < coneL R u) (c : ℝ)
    (gap : ∀ z ∈ s, ∀ d : E, 0 < coneL R d → c * coneL R d ≤ ⟪R d, J z d⟫_ℝ)
    (p : E) :
    μ { x | ∃ X : ℝ → E, X 0 = x ∧
      Tendsto (fun t : ℝ => Real.exp (-c*t) • (X t - p)) atTop (𝓝 0) ∧
      ∀ t : ℝ, 0 ≤ t → X t ∈ s ∧ HasDerivAt X (F (X t)) t } = 0 := by
  apply coneL_null μ hu
  rintro x ⟨X,rfl,lx,hx⟩ y ⟨Y,rfl,ly,hy⟩
  exact shift_chord_comparison cv hJ hR c gap hx hy lx ly

/-- For a strictly positive shift, staying in the ball suffices.
No convergence or measurable choice of trajectories is assumed. -/
theorem ordinary_trap_null (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {p : E} {δ c : ℝ} {F : E → E} {J : E → E →L[ℝ] E}
    (hJ : ∀ z ∈ Metric.ball p δ, HasFDerivAt F (J z) z)
    {R : E →L[ℝ] E} (hR : ∀ x y : E, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ)
    {u : E} (hu : 0 < coneL R u) (hc : 0 < c)
    (gap : ∀ z ∈ Metric.ball p δ, ∀ d : E, 0 < coneL R d →
      c * coneL R d ≤ ⟪R d, J z d⟫_ℝ) :
    μ { x | ∃ X : ℝ → E, X 0 = x ∧
      ∀ t : ℝ, 0 ≤ t → X t ∈ Metric.ball p δ ∧ HasDerivAt X (F (X t)) t } = 0 := by
  refine measure_mono_null ?_ (shift_basin_null μ (convex_ball p δ) hJ hR hu c gap p)
  rintro x ⟨X,rfl,hx⟩
  refine ⟨X,rfl,?_,hx⟩
  have hto : Tendsto (fun t : ℝ => -c * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
  have hdec := Real.tendsto_exp_atBot.comp hto
  apply squeeze_zero_norm' (a := fun t => Real.exp (-c * t) * δ)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have h := Metric.mem_ball.mp (hx t ht).1
    rw [dist_eq_norm] at h
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left h.le (Real.exp_pos _).le
  · simpa using hdec.mul_const δ

#print axioms shift_chord_comparison
#print axioms shift_basin_null
#print axioms ordinary_trap_null

end Dynamics
