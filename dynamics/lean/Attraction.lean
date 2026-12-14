import KernelBasin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# A strict linearized gap gives a positive-measure basin

After quotienting by the phase rotation, the finite lower witnesses
have a negative definite linearization of the vector field. A local
estimate on the field, a first-crossing argument and an exponential
integrating factor give a whole ball of convergence.
-/

open Filter Set Topology MeasureTheory Asymptotics
open scoped InnerProductSpace

namespace Dynamics.ChartFlow

/-- If the derivative is nonpositive as long as a function is below
a fixed ceiling, it cannot rise above its initial value below the ceiling. -/
private theorem first_crossing_bound {g : ℝ → ℝ} {R : ℝ}
    (h0 : g 0 < R) (hcont : ContinuousOn g (Ici 0))
    (hd : ∀ t : ℝ, 0 < t → g t < R → ∃ a : ℝ, a ≤ 0 ∧ HasDerivAt g a t)
    {t : ℝ} (ht : 0 ≤ t) : g t ≤ g 0 := by
  by_contra! h
  let m := min (g t) R
  have hm : g 0 < m := lt_min h h0
  let A := Icc 0 t ∩ g ⁻¹' Ici m
  have hA : IsCompact A := by
    have hs : IsClosed A :=
      (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    exact isCompact_Icc.of_isClosed_subset hs inter_subset_left
  obtain ⟨b, hb⟩ := hA.exists_isLeast ⟨t, ⟨ht, le_rfl⟩, min_le_left (g t) R⟩
  have hbm : m ≤ g b := hb.1.2
  have hb0 : 0 < b := hb.1.1.1.lt_of_ne (by
    intro he
    exact (not_le_of_gt hm) (he.symm ▸ hbm))
  have hderiv (x : ℝ) (hx : x ∈ Ioo 0 b) :
      ∃ a : ℝ, a ≤ 0 ∧ HasDerivAt g a x := by
    have hsmall : g x < m := by
      by_contra! hge
      exact (not_le_of_gt hx.2) (hb.2 (show x ∈ A from
        ⟨⟨hx.1.le, hx.2.le.trans hb.1.1.2⟩, hge⟩))
    exact hd x hx.1 (hsmall.trans_le (min_le_right _ _))
  obtain ⟨u,hu,hslope⟩ := exists_deriv_eq_slope g hb0 (hcont.mono Icc_subset_Ici_self)
    (fun x hx => (hderiv x hx).choose_spec.2.differentiableAt.differentiableWithinAt)
  obtain ⟨a,ha,hua⟩ := hderiv u hu
  have hpos : 0 < deriv g u := hslope.symm ▸
    div_pos (sub_pos.mpr (hm.trans_le hbm)) (sub_pos.mpr hb0)
  exact (not_le_of_gt hpos) (hua.deriv.trans_le ha)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem radial_dissipation (f : ChartFlow E) (hz : f.F 0 = 0)
    {c : ℝ} (hc : 0 < c) (ha : ∀ v : E, ⟪v,f.J 0 v⟫_ℝ ≤ -c * ‖v‖^2) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : E, ‖v‖ < r → 2 * ⟪v,f.F v⟫_ℝ + c * ‖v‖^2 ≤ 0 := by
  have hrem : (fun z => f.F z - f.J 0 z) =o[𝓝 (0 : E)] (fun z => z) := by
    simpa only [hz, sub_zero] using hasFDerivAtFilter_iff_isLittleO.mp (f.dF 0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hrem.def (half_pos hc))
  refine ⟨r, hr, fun v hv => ?_⟩
  have hlin : ⟪v, f.F v - f.J 0 v⟫_ℝ ≤ ‖v‖ * (c / 2 * ‖v‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (hball v (by simpa only [Metric.mem_ball, dist_zero_right] using hv)) (norm_nonneg _))
  rw [inner_sub_right] at hlin
  linarith only [hlin, ha v]

theorem attraction_bound (f : ChartFlow E) (hz : f.F 0 = 0)
    {c : ℝ} (hc : 0 < c) (ha : ∀ v : E, ⟪v,f.J 0 v⟫_ℝ ≤ -c * ‖v‖^2) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball (0:E) r, ∀ t : ℝ, 0 ≤ t →
      ‖f.φ t x‖^2 ≤ ‖x‖^2 * Real.exp (-c*t) := by
  obtain ⟨r,hr,hlocal⟩ := f.radial_dissipation hz hc ha
  refine ⟨r,hr,?_⟩
  intro x hx t ht
  let g := fun u : ℝ => ‖f.φ u x‖^2 * Real.exp (c*u)
  have hg0 : g 0 = ‖x‖^2 := by simp [g, f.init]
  have h0 : g 0 < r^2 := by
    rw [hg0, sq_lt_sq₀ (norm_nonneg _) hr.le]
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hderiv (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt g ((2 * ⟪f.φ u x, f.F (f.φ u x)⟫_ℝ + c * ‖f.φ u x‖^2) * Real.exp (c*u)) u := by
    have he : HasDerivAt (fun s : ℝ => Real.exp (c*s)) (Real.exp (c*u) * c) u := by
      simpa only [mul_one] using ((hasDerivAt_id' u).const_mul c).exp
    convert (f.ode x u hu).norm_sq.mul he using 1
    ring
  have hcont : ContinuousOn g (Ici 0) :=
    fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  have hbound : g t ≤ g 0 := by
    apply first_crossing_bound h0 hcont _ ht
    intro u hu hg
    have hsmall : ‖f.φ u x‖ < r := by
      apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
      exact lt_of_le_of_lt (le_mul_of_one_le_right (sq_nonneg _)
        (Real.one_le_exp_iff.mpr (mul_nonneg hc.le hu.le))) hg
    exact ⟨_, mul_nonpos_of_nonpos_of_nonneg (hlocal _ hsmall)
      (Real.exp_pos _).le, hderiv u hu.le⟩
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact hbound.trans_eq hg0

theorem attraction (f : ChartFlow E) (hz : f.F 0 = 0)
    {c : ℝ} (hc : 0 < c) (ha : ∀ v : E, ⟪v,f.J 0 v⟫_ℝ ≤ -c * ‖v‖^2) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball (0:E) r,
      Tendsto (fun t => f.φ t x) atTop (𝓝 0) := by
  obtain ⟨r,hr,hbound⟩ := f.attraction_bound hz hc ha
  refine ⟨r,hr,?_⟩
  intro x hx
  have hupper : Tendsto (fun t : ℝ => ‖x‖^2 * Real.exp (-c*t)) atTop (𝓝 0) := by
    have hr' : Tendsto (fun t : ℝ => -c*t) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hc)).mpr tendsto_id
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp hr').const_mul (‖x‖^2)
  have hsq : Tendsto (fun t => ‖f.φ t x‖^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · exact Eventually.of_forall fun _ => sq_nonneg _
    · exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht => hbound x hx t ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

theorem attraction_pos [MeasurableSpace E] (f : ChartFlow E) (μ : Measure E)
    [μ.IsOpenPosMeasure] (hz : f.F 0 = 0)
    {c : ℝ} (hc : 0 < c) (ha : ∀ v : E, ⟪v,f.J 0 v⟫_ℝ ≤ -c * ‖v‖^2) :
    0 < μ {x | Tendsto (fun t => f.φ t x) atTop (𝓝 0)} := by
  obtain ⟨r,hr,hball⟩ := f.attraction hz hc ha
  exact (Metric.measure_ball_pos μ 0 hr).trans_le
    (measure_mono (fun x hx => hball x hx))

#print axioms radial_dissipation
#print axioms attraction_bound
#print axioms attraction
#print axioms attraction_pos

end Dynamics.ChartFlow
