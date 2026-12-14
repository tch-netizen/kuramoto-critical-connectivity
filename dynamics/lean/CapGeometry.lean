import ConeCover
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex windows for a prescribed directional accuracy

A truncated circular cone keeps every chord within the region
where the same Taylor estimate holds. The cap lives in the whole
ambient space, so no relative-topology convention is needed.
-/

namespace Dynamics

open Set Metric
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem convex_strict_angle (e : E) {α : ℝ} (hα : 0 ≤ α) :
    Convex ℝ {z | α * ‖z‖ < ⟪z,e⟫_ℝ} := by
  intro x hx y hy a b ha hb hab
  change α * ‖x‖ < ⟪x,e⟫_ℝ at hx
  change α * ‖y‖ < ⟪y,e⟫_ℝ at hy
  change α * ‖a • x + b • y‖ < ⟪a • x + b • y,e⟫_ℝ
  calc
    α * ‖a • x + b • y‖ ≤ α * (a * ‖x‖ + b * ‖y‖) := by
      apply mul_le_mul_of_nonneg_left _ hα
      simpa only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
        norm_add_le (a • x) (b • y)
    _ = a * (α * ‖x‖) + b * (α * ‖y‖) := by ring
    _ < a * ⟪x,e⟫_ℝ + b * ⟪y,e⟫_ℝ := by
      rcases ha.eq_or_lt with h | h
      · have hb' : 0 < b := by linarith
        exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le ha)
          (mul_lt_mul_of_pos_left hy hb')
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h)
          (mul_le_mul_of_nonneg_left hy.le hb)
    _ = ⟪a • x + b • y,e⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]

theorem secantDir_norm {z : E} (hz : 0 < ‖z‖) : ‖secantDir z‖ = 1 := by
  rw [secantDir, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz.le), inv_mul_cancel₀ hz.ne']

theorem secantDir_angle_iff {z e : E} (hz : 0 < ‖z‖) (α : ℝ) :
    α < ⟪secantDir z,e⟫_ℝ ↔ α * ‖z‖ < ⟪z,e⟫_ℝ := by
  rw [secantDir, real_inner_smul_left, lt_inv_mul_iff₀ hz, mul_comm ‖z‖ α]

/-- Given a unit direction and a prescribed directional accuracy,
produce an ambient open cap and a convex truncated cone. -/
theorem exists_convex_cap (e : E) (he : ‖e‖ = 1)
    {ε δ : ℝ} (hε : 0 < ε) (_hδ : 0 < δ) :
    ∃ C : Set E, IsOpen C ∧ e ∈ C ∧ ∃ s : Set E, Convex ℝ s ∧
      (∀ z ∈ s, 0 < ‖z‖ ∧ ‖z‖ < δ ∧ ‖secantDir z - e‖ < ε) ∧
      (∀ z : E, 0 < ‖z‖ → ‖z‖ < δ → secantDir z ∈ C → z ∈ s) := by
  let α := max 0 (1 - ε^2 / 2)
  let C := {v : E | α < ⟪v,e⟫_ℝ}
  let s := ball (0 : E) δ ∩ {z | α * ‖z‖ < ⟪z,e⟫_ℝ}
  have hα : 0 ≤ α := le_max_left _ _
  have hα' : 1 - ε^2 / 2 ≤ α := le_max_right _ _
  refine ⟨C, isOpen_lt continuous_const (continuous_id.inner continuous_const), ?_,
    s, (convex_ball _ _).inter (convex_strict_angle e hα), ?_, ?_⟩
  · change max 0 (1 - ε^2 / 2) < ⟪e,e⟫_ℝ
    rw [real_inner_self_eq_norm_sq, he]
    exact max_lt (by norm_num) (by linarith [sq_pos_of_pos hε])
  · rintro z ⟨hz, ha⟩
    change α * ‖z‖ < ⟪z,e⟫_ℝ at ha
    have hz' : 0 < ‖z‖ := by
      apply norm_pos_iff.mpr
      intro heq
      simp [heq] at ha
    refine ⟨hz', by simpa only [mem_ball, dist_zero_right] using hz, ?_⟩
    have ha' := (secantDir_angle_iff hz' α).mpr ha
    apply lt_of_pow_lt_pow_left₀ 2 hε.le
    rw [norm_sub_sq_real, secantDir_norm hz', he]
    linarith
  · intro z hz hzδ hc
    exact ⟨by simpa only [mem_ball, dist_zero_right] using hzδ,
      (secantDir_angle_iff hz α).mp hc⟩

#print axioms convex_strict_angle
#print axioms exists_convex_cap

end Dynamics
