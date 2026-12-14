import LocalBasin
import ConeCover
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniformizing the strict sign by a compact tube and a scalar mean value
theorem. The two spatial arguments are independent: one is the end of
a radius, the other is the intermediate point selected on that radius. -/
open Set Filter Topology
open scoped InnerProductSpace
namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem uniform_gap {R : E →L[ℝ] E} {e : E}
    {J : E → E →L[ℝ] E} {H : E → E →L[ℝ] E →L[ℝ] E}
    (hj : Continuous J) (hh : Continuous H)
    (strict : ∀ d : E, d ≠ 0 → 0 ≤ coneL R d →
        0 < ⟪R d, J 0 d⟫_ℝ ∨ 0 < ⟪R d, H 0 e d⟫_ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x z w : E, ‖x‖ < δ → ‖z‖ < δ → ‖w-e‖ < δ →
      ∀ d : E, 0 < coneL R d →
      0 < ⟪R d, J x d⟫_ℝ ∨ 0 < ⟪R d,H z w d⟫_ℝ := by
  let S : Set E := Metric.sphere (0:E) 1 ∩ {d : E | 0 ≤ coneL R d}
  have hs : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_le continuous_const (coneL_continuous R))
  let T := (E × E × E) × E
  let U : Set T := {a | 0 < ⟪R a.2, J a.1.1 a.2⟫_ℝ} ∪
    {a | 0 < ⟪R a.2,H a.1.2.1 a.1.2.2 a.2⟫_ℝ}
  have hu : IsOpen U := by
    apply IsOpen.union
    · exact isOpen_lt continuous_const ((R.continuous.comp continuous_snd).inner
        ((hj.comp continuous_fst.fst).clm_apply continuous_snd))
    · exact isOpen_lt continuous_const ((R.continuous.comp continuous_snd).inner
        (((hh.comp continuous_fst.snd.fst).clm_apply continuous_fst.snd.snd).clm_apply continuous_snd))
  have hin : ({((0:E),(0:E),e)} : Set (E × E × E)) ×ˢ S ⊆ U := by
    rintro ⟨p,d⟩ ⟨ha,hd⟩
    change p = ((0:E),0,e) at ha
    subst p
    have hn : ‖d‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hd.1
    exact strict d (norm_pos_iff.mp (by rw [hn]; norm_num)) hd.2
  obtain ⟨u,v,ho,_,h0,hv,hm⟩ := generalized_tube_lemma isCompact_singleton hs hu hin
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp ho _ (h0 (mem_singleton _))
  refine ⟨δ,hδ,?_⟩
  intro x z w hx hz hw d hd
  have hp : (x,z,w) ∈ u := hb (by
    change max (dist x 0) (max (dist z 0) (dist w e)) < δ
    rw [max_lt_iff, max_lt_iff, dist_zero_right, dist_zero_right, dist_eq_norm_sub]
    exact ⟨hx,hz,hw⟩)
  have hn : 0 < ‖d‖ := norm_pos_iff.mpr (by intro h; simp [h] at hd)
  let a := ‖d‖⁻¹
  have ha : 0 < a := inv_pos.mpr hn
  have hs' : a • d ∈ S := by
    constructor
    · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
      exact inv_mul_cancel₀ hn.ne'
    · change 0 ≤ ⟪R (a • d), a • d⟫_ℝ
      rw [map_smul,real_inner_smul_left,real_inner_smul_right]
      exact (mul_pos ha (mul_pos ha hd)).le
  have ht := hm (a := ((x,z,w),a • d)) ⟨hp,hv hs'⟩
  change 0 < ⟪R (a • d), J x (a • d)⟫_ℝ ∨ 0 < ⟪R (a • d), H z w (a • d)⟫_ℝ at ht
  simpa only [map_smul,real_inner_smul_left,real_inner_smul_right,mul_pos_iff_of_pos_left ha]
    using ht

theorem radial_gap {R : E →L[ℝ] E} {e : E}
    {J : E → E →L[ℝ] E} {H : E → E →L[ℝ] E →L[ℝ] E}
    (hj : ∀ z, HasFDerivAt J (H z) z) (hh : Continuous H)
    (weak : ∀ d, 0 ≤ ⟪R d, J 0 d⟫_ℝ)
    (strict : ∀ d : E, d ≠ 0 → 0 ≤ coneL R d →
        0 < ⟪R d, J 0 d⟫_ℝ ∨ 0 < ⟪R d, H 0 e d⟫_ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, 0 < ‖x‖ → ‖x‖ < δ → ‖secantDir x - e‖ < δ →
      ∀ d : E, 0 < coneL R d → 0 ≤ ⟪R d, J x d⟫_ℝ := by
  obtain ⟨δ,hδ,hg⟩ := uniform_gap (continuous_iff_continuousAt.mpr
    fun z => (hj z).continuousAt) hh strict
  refine ⟨δ,hδ,?_⟩
  intro x hx hx' he d hd
  let g : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (innerSL ℝ (R d)).comp (ContinuousLinearMap.apply ℝ E d)
  have hf : ∀ z ∈ Metric.ball (0:E) δ,
      HasFDerivWithinAt (fun a => g (J a)) (g.comp (H z)) (Metric.ball 0 δ) z :=
    fun z _ => (g.hasFDerivAt.comp z (hj z)).hasFDerivWithinAt
  have h0 : (0:E) ∈ Metric.ball (0:E) δ := Metric.mem_ball_self hδ
  have hm : x ∈ Metric.ball (0:E) δ := by simpa using hx'
  obtain ⟨z,hz,ha⟩ := domain_mvt hf (convex_ball _ _) h0 hm
  have hb := (convex_ball _ _).segment_subset h0 hm hz
  have hz' : ‖z‖ < δ := by simpa using hb
  rcases hg x z (secantDir x) hx' hz' he d hd with h|h
  · exact h.le
  rw [sub_zero] at ha
  change g (J x) - g (J 0) = g (H z x) at ha
  have hh' : 0 < g (H z (secantDir x)) := h
  rw [secantDir,map_smul,map_smul,smul_eq_mul] at hh'
  have ht : 0 < g (H z x) := (mul_pos_iff_of_pos_left (inv_pos.mpr hx)).mp hh'
  exact (weak d).trans (sub_nonneg.mp (ha.symm ▸ ht.le : 0 ≤ g (J x) - g (J 0)))

#print axioms radial_gap
end Dynamics
