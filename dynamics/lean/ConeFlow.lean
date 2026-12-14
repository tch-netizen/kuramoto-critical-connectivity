import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-trajectory cone comparison

The involution R changes the sign of the complementary component.
Only its symmetry and its action on the actual difference are needed.
The operator J may vary arbitrarily with time. In applications it is
the mean of the symmetric Jacobian on the chord between the orbits.
-/

namespace Dynamics
open Set Filter Topology
open scoped InnerProductSpace

/-- Monotonicity only on the open positive part rules out a positive
initial value for a scalar function tending to zero. No bound on its
derivative at zeroes is necessary. -/
theorem cone_nonpos_of_tendsto {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t : ℝ, 0 < t → 0 < f t → ∃ a : ℝ, 0 ≤ a ∧ HasDerivAt f a t)
    (hlim : Tendsto f atTop (𝓝 0)) : f 0 ≤ 0 := by
  by_contra! h₀
  have hh : 0 < f 0 / 2 := half_pos h₀
  obtain ⟨b, hb, hfb⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hlim.eventually (gt_mem_nhds hh))).exists
  let A := Icc 0 b ∩ f ⁻¹' Iic (f 0 / 2)
  have hA : IsCompact A := by
    have hclosed : IsClosed A :=
      (hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    exact isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨c, hleast⟩ := hA.exists_isLeast ⟨b, ⟨hb, le_rfl⟩, hfb.le⟩
  have h0c : 0 ≤ c := hleast.1.1.1
  have hcb : c ≤ b := hleast.1.1.2
  have hfc : f c ≤ f 0 / 2 := hleast.1.2
  have hderiv (x : ℝ) (hx : x ∈ interior (Icc 0 c)) :
      DifferentiableAt ℝ f x ∧ 0 ≤ deriv f x := by
    rw [interior_Icc] at hx
    have hfx : f 0 / 2 < f x := by
      by_contra! h
      exact (not_le_of_gt hx.2) (hleast.2
        (show x ∈ A from ⟨⟨hx.1.le, hx.2.le.trans hcb⟩, h⟩))
    obtain ⟨a, ha, hxa⟩ := hd x hx.1 (hh.trans hfx)
    exact ⟨hxa.differentiableAt, hxa.deriv.symm ▸ ha⟩
  have hm : MonotoneOn f (Icc 0 c) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 c) (hc.mono Icc_subset_Ici_self)
      (fun x hx => (hderiv x hx).1.differentiableWithinAt)
      (fun x hx => (hderiv x hx).2)
  have hle := hm (left_mem_Icc.mpr h0c) (right_mem_Icc.mpr h0c) h0c
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def coneL (R : E →L[ℝ] E) (x : E) : ℝ := ⟪R x, x⟫_ℝ

theorem coneL_continuous (R : E →L[ℝ] E) : Continuous (coneL R) :=
  R.continuous.inner continuous_id

@[simp] theorem coneL_zero (R : E →L[ℝ] E) : coneL R 0 = 0 := by simp [coneL]

theorem coneL_split {R : E →L[ℝ] E} {x u w : E}
    (hu : x = u+w) (hw : R x = u-w) :
    coneL R x = ‖u‖^2 - ‖w‖^2 := by
  rw [coneL, hw, hu, inner_sub_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm w u]
  ring

/-- Symmetry cancels the mixed terms in the derivative exactly. -/
theorem coneL_hasDerivAt {R : E →L[ℝ] E}
    (hR : ∀ x y : E, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ)
    {d : ℝ → E} {J : E →L[ℝ] E} {t : ℝ}
    (hd : HasDerivAt d (J (d t)) t)
    (hs : ∀ x y : E, ⟪x,J y⟫_ℝ = ⟪y,J x⟫_ℝ)
    {u w : E} (hu : d t = u+w) (hw : R (d t) = u-w) :
    HasDerivAt (fun s => coneL R (d s))
      (2 * (⟪u,J u⟫_ℝ - ⟪w,J w⟫_ℝ)) t := by
  have hRd : HasDerivAt (fun s => R (d s)) (R (J (d t))) t :=
    R.hasFDerivAt.comp_hasDerivAt t hd
  have h := hRd.inner ℝ hd
  have he : ⟪R (d t), J (d t)⟫_ℝ + ⟪R (J (d t)), d t⟫_ℝ =
      2 * (⟪u,J u⟫_ℝ - ⟪w,J w⟫_ℝ) := by
    rw [hR (J (d t)), real_inner_comm (R (d t)) (J (d t)), hw, hu, map_add,
      inner_sub_left, inner_add_right, inner_add_right, hs u w]
    ring
  rw [he] at h
  exact h

theorem cone_flow_nonpos (R : E →L[ℝ] E)
    (hR : ∀ x y : E, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ)
    (d : ℝ → E) (J : ℝ → E →L[ℝ] E)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt d (J t (d t)) t)
    (hs : ∀ t : ℝ, 0 < t → ∀ x y : E, ⟪x,J t y⟫_ℝ = ⟪y,J t x⟫_ℝ)
    (hgap : ∀ t : ℝ, 0 < t → 0 < coneL R (d t) → ∃ u w : E,
      d t = u+w ∧ R (d t) = u-w ∧ ⟪w,J t w⟫_ℝ ≤ ⟪u,J t u⟫_ℝ)
    (hlim : Tendsto d atTop (𝓝 0)) : coneL R (d 0) ≤ 0 := by
  apply cone_nonpos_of_tendsto (f := fun t => coneL R (d t))
  · exact (coneL_continuous R).comp_continuousOn
      (show ContinuousOn d (Ici 0) from fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  · intro t ht hpos
    obtain ⟨u, w, hu, hw, hle⟩ := hgap t ht hpos
    exact ⟨_, mul_nonneg (by norm_num) (sub_nonneg.mpr hle),
      coneL_hasDerivAt hR (hd t ht.le) (hs t ht) hu hw⟩
  · have ht := ((coneL_continuous R).tendsto 0).comp hlim
    rw [coneL_zero] at ht
    exact ht


/-- With an integrating factor, a time-dependent common bound on both
blocks suffices. The bound is allowed to change sign. -/
theorem cone_flow_nonpos_exp (R : E →L[ℝ] E)
    (hR : ∀ x y : E, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ)
    (d : ℝ → E) (J : ℝ → E →L[ℝ] E)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt d (J t (d t)) t)
    (hs : ∀ t : ℝ, 0 < t → ∀ x y : E, ⟪x,J t y⟫_ℝ = ⟪y,J t x⟫_ℝ)
    (g r : ℝ → ℝ)
    (hg : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (2 * r t) t)
    (hgap : ∀ t : ℝ, 0 < t → 0 < coneL R (d t) → ∃ u w : E,
      d t = u+w ∧ R (d t) = u-w ∧
      -(r t) * ‖u‖^2 ≤ ⟪u,J t u⟫_ℝ ∧ ⟪w,J t w⟫_ℝ ≤ -(r t) * ‖w‖^2)
    (hlim : Tendsto (fun t => Real.exp (g t) * coneL R (d t)) atTop (𝓝 0)) :
    coneL R (d 0) ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (Real.exp_pos (g 0))
  apply cone_nonpos_of_tendsto (f := fun t => Real.exp (g t) * coneL R (d t)) _ _ hlim
  · intro t ht
    exact ((hg t ht).exp.continuousAt.mul
      ((coneL_continuous R).continuousAt.comp (hd t ht).continuousAt)).continuousWithinAt
  · intro t ht hpos
    have hp : 0 < coneL R (d t) := pos_of_mul_pos_right hpos (Real.exp_pos _).le
    obtain ⟨u, w, hu, hw, hlu, hlw⟩ := hgap t ht hp
    have hder := (hg t ht.le).exp.mul (coneL_hasDerivAt hR (hd t ht.le) (hs t ht) hu hw)
    refine ⟨_, ?_, hder⟩
    change 0 ≤ Real.exp (g t) * (2 * r t) * coneL R (d t) +
      Real.exp (g t) * (2 * (⟪u,J t u⟫_ℝ - ⟪w,J t w⟫_ℝ))
    rw [coneL_split hu hw, mul_assoc, ← mul_add]
    apply mul_nonneg (Real.exp_pos _).le
    linarith only [hlu, hlw]

/-- Outside the kernel a bounded primitive of the loss rate suffices.
Only the *difference* of the two trajectories must tend to zero. -/
theorem cone_flow_nonpos_primitive (R : E →L[ℝ] E)
    (hR : ∀ x y : E, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ)
    (d : ℝ → E) (J : ℝ → E →L[ℝ] E)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt d (J t (d t)) t)
    (hs : ∀ t : ℝ, 0 < t → ∀ x y : E, ⟪x,J t y⟫_ℝ = ⟪y,J t x⟫_ℝ)
    (g r : ℝ → ℝ) (M : ℝ)
    (hg : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (2 * r t) t)
    (hM : ∀ t : ℝ, 0 ≤ t → g t ≤ M)
    (hgap : ∀ t : ℝ, 0 < t → 0 < coneL R (d t) → ∃ u w : E,
      d t = u+w ∧ R (d t) = u-w ∧
      -(r t) * ‖u‖^2 ≤ ⟪u,J t u⟫_ℝ ∧ ⟪w,J t w⟫_ℝ ≤ -(r t) * ‖w‖^2)
    (hlim : Tendsto d atTop (𝓝 0)) : coneL R (d 0) ≤ 0 := by
  apply cone_flow_nonpos_exp R hR d J hd hs g r hg hgap
  have ht := ((coneL_continuous R).tendsto 0).comp hlim
  rw [coneL_zero] at ht
  apply squeeze_zero_norm' (a := fun t => Real.exp M * ‖coneL R (d t)‖)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hM t h)) (norm_nonneg _)
  · simpa using ht.norm.const_mul (Real.exp M)

/-- Ordinary unstable directions. A bounded trajectory pair cannot
start strictly in the expanding cone even without common convergence. -/
theorem cone_flow_nonpos_bounded (R : E →L[ℝ] E)
    (hR : ∀ x y : E, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ)
    (d : ℝ → E) (J : ℝ → E →L[ℝ] E)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt d (J t (d t)) t)
    (hs : ∀ t : ℝ, 0 < t → ∀ x y : E, ⟪x,J t y⟫_ℝ = ⟪y,J t x⟫_ℝ)
    {c M : ℝ} (hc : 0 < c)
    (hgap : ∀ t : ℝ, 0 < t → 0 < coneL R (d t) → ∃ u w : E,
      d t = u+w ∧ R (d t) = u-w ∧
      c * ‖u‖^2 ≤ ⟪u,J t u⟫_ℝ ∧ ⟪w,J t w⟫_ℝ ≤ c * ‖w‖^2)
    (hM : ∀ t : ℝ, 0 ≤ t → ‖d t‖ ≤ M) :
    coneL R (d 0) ≤ 0 := by
  apply cone_flow_nonpos_exp R hR d J hd hs (fun t => (2 * -c) * t) (fun _ => -c)
  · intro t _
    simpa using (hasDerivAt_id' t).const_mul (2 * -c)
  · simpa only [neg_neg] using hgap
  · have hto : Tendsto (fun t : ℝ => (2 * -c) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith : 2 * -c < 0)
    have hdec := Real.tendsto_exp_atBot.comp hto
    apply squeeze_zero_norm' (a := fun t => Real.exp (2 * -c * t) * (‖R‖ * M * M))
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have ht := hM t h
      have hu := (R.le_opNorm (d t)).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg R))
      exact (norm_inner_le_norm (𝕜 := ℝ) (R (d t)) (d t)).trans
        (mul_le_mul hu ht (norm_nonneg _) ((norm_nonneg _).trans hu))
    · simpa using hdec.mul_const (‖R‖ * M * M)


open MeasureTheory

/-- Construct the bounded integrating exponent from an integrable loss
rate. Extension by the value at zero makes the derivative at the left
endpoint an ordinary two-sided derivative. -/
theorem cone_exists_primitive {r : ℝ → ℝ} (hc : ContinuousOn r (Ici 0))
    (hi : IntegrableOn r (Ici 0)) :
    ∃ (g : ℝ → ℝ) (M : ℝ), (∀ t : ℝ, 0 ≤ t → HasDerivAt g (2 * r t) t) ∧
      ∀ t : ℝ, 0 ≤ t → g t ≤ M := by
  let H : ℝ → ℝ := fun t => r (max 0 t)
  have hH : Continuous H :=
    hc.comp_continuous (continuous_const.max continuous_id) (fun t => show 0 ≤ max (0:ℝ) t from le_max_left 0 t)
  have heq (t : ℝ) (h : 0 ≤ t) : H t = r t := by simp [H, max_eq_right h]
  have hI : IntegrableOn H (Ici 0) :=
    hi.congr_fun (fun t ht => (heq t ht).symm) measurableSet_Ici
  refine ⟨fun t => 2 * ∫ x in (0 : ℝ)..t, H x, 2 * ∫ x in Ici (0 : ℝ), ‖H x‖, ?_, ?_⟩
  · intro t ht
    rw [← heq t ht]
    exact (intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable 0 t)
      (hH.stronglyMeasurableAtFilter volume (𝓝 t)) hH.continuousAt).const_mul 2
  · intro t ht
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [intervalIntegral.integral_of_le ht]
    refine (le_trans (le_abs_self _) ?_)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hI.norm ?_ ?_)
    · exact ae_of_all _ (fun x => norm_nonneg _)
    · exact ae_of_all _ (fun x hx => (show 0 < x from hx.1).le)

/-- The integrable-loss case of the two-trajectory comparison. -/
theorem cone_flow_nonpos_integrable (R : E →L[ℝ] E)
    (hR : ∀ x y : E, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ)
    (d : ℝ → E) (J : ℝ → E →L[ℝ] E)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt d (J t (d t)) t)
    (hs : ∀ t : ℝ, 0 < t → ∀ x y : E, ⟪x,J t y⟫_ℝ = ⟪y,J t x⟫_ℝ)
    (r : ℝ → ℝ) (hc : ContinuousOn r (Ici 0)) (hi : IntegrableOn r (Ici 0))
    (hgap : ∀ t : ℝ, 0 < t → 0 < coneL R (d t) → ∃ u w : E,
      d t = u+w ∧ R (d t) = u-w ∧
      -(r t) * ‖u‖^2 ≤ ⟪u,J t u⟫_ℝ ∧ ⟪w,J t w⟫_ℝ ≤ -(r t) * ‖w‖^2)
    (hlim : Tendsto d atTop (𝓝 0)) : coneL R (d 0) ≤ 0 := by
  obtain ⟨g, M, hg, hM⟩ := cone_exists_primitive hc hi
  exact cone_flow_nonpos_primitive R hR d J hd hs g r M hg hM hgap hlim


/-- Scalar comparison with an integrating exponent. This version also
applies to a scalar mean-value argument along the chord, for which an
operator equation for the derivative of the full difference is not needed. -/
theorem cone_nonpos_exp {f g r : ℝ → ℝ}
    (hc : ContinuousOn f (Ici 0))
    (hg : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (2 * r t) t)
    (hd : ∀ t : ℝ, 0 < t → 0 < f t →
      ∃ a : ℝ, -(2 * r t) * f t ≤ a ∧ HasDerivAt f a t)
    (hlim : Tendsto (fun t => Real.exp (g t) * f t) atTop (𝓝 0)) : f 0 ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (Real.exp_pos (g 0))
  apply cone_nonpos_of_tendsto (f := fun t => Real.exp (g t) * f t) _ _ hlim
  · intro t ht
    exact (hg t ht).exp.continuousAt.continuousWithinAt.mul (hc t ht)
  · intro t ht hpos
    obtain ⟨a, ha, hfa⟩ := hd t ht (pos_of_mul_pos_right hpos (Real.exp_pos _).le)
    refine ⟨_, ?_, (hg t ht.le).exp.mul hfa⟩
    change 0 ≤ Real.exp (g t) * (2 * r t) * f t + Real.exp (g t) * a
    rw [mul_assoc, ← mul_add]
    exact mul_nonneg (Real.exp_pos _).le (by linarith only [ha])

theorem cone_nonpos_integrable {f r : ℝ → ℝ}
    (hc : ContinuousOn f (Ici 0)) (hr : ContinuousOn r (Ici 0))
    (hi : IntegrableOn r (Ici 0))
    (hd : ∀ t : ℝ, 0 < t → 0 < f t →
      ∃ a : ℝ, -(2 * r t) * f t ≤ a ∧ HasDerivAt f a t)
    (hlim : Tendsto f atTop (𝓝 0)) : f 0 ≤ 0 := by
  obtain ⟨g, M, hg, hM⟩ := cone_exists_primitive hr hi
  apply cone_nonpos_exp hc hg hd
  apply squeeze_zero_norm' (a := fun t => Real.exp M * ‖f t‖)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hM t h)) (norm_nonneg _)
  · simpa using hlim.norm.const_mul (Real.exp M)

theorem cone_nonpos_bounded {f : ℝ → ℝ} {c M : ℝ}
    (hc : ContinuousOn f (Ici 0)) (hpos : 0 < c)
    (hd : ∀ t : ℝ, 0 < t → 0 < f t →
      ∃ a : ℝ, 2 * c * f t ≤ a ∧ HasDerivAt f a t)
    (hM : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M) : f 0 ≤ 0 := by
  apply cone_nonpos_exp (g := fun t => (2 * -c) * t) (r := fun _ => -c) hc
  · intro t _
    simpa using (hasDerivAt_id' t).const_mul (2 * -c)
  · simpa only [mul_neg, neg_neg] using hd
  · have hto : Tendsto (fun t : ℝ => (2 * -c) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith : 2 * -c < 0)
    have hdec := Real.tendsto_exp_atBot.comp hto
    apply squeeze_zero_norm' (a := fun t => Real.exp (2 * -c * t) * M)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hM t h) (Real.exp_pos _).le
    · simpa using hdec.mul_const M

end Dynamics

#print axioms Dynamics.coneL_split
#print axioms Dynamics.coneL_hasDerivAt
#print axioms Dynamics.cone_flow_nonpos

#print axioms Dynamics.cone_flow_nonpos_primitive
#print axioms Dynamics.cone_flow_nonpos_bounded

#print axioms Dynamics.cone_exists_primitive
#print axioms Dynamics.cone_flow_nonpos_integrable

#print axioms Dynamics.cone_nonpos_integrable
#print axioms Dynamics.cone_nonpos_bounded
