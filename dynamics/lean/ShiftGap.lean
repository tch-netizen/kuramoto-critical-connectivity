import Reflector
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A fixed spectral shift and a uniform local cone inequality

Choose c once in the prescribed interval outside the finite real spectrum.
For R = J(p) - c I the gap at the center is ‖R d‖². Compactness of the
unit sphere then supplies a ball on which the same choice of c and R
works for every nonzero difference vector.
-/

namespace Dynamics

open Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Extend strict positivity at the center to a whole neighborhood,
uniformly over the directions of all nonzero difference vectors. -/
theorem uniform_shift_gap {J : E → E →L[ℝ] E} {p : E} {c : ℝ} {R : E →L[ℝ] E}
    (hj : Continuous J)
    (hp : ∀ d : E, d ≠ 0 → c * coneL R d < ⟪R d, J p d⟫_ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.ball p δ, ∀ d : E,
      d ≠ 0 → c * coneL R d < ⟪R d, J z d⟫_ℝ := by
  let U : Set (E × E) := {q | c * coneL R q.2 < ⟪R q.2, J q.1 q.2⟫_ℝ}
  have hu : IsOpen U :=
    isOpen_lt (continuous_const.mul ((coneL_continuous R).comp continuous_snd))
      ((R.continuous.comp continuous_snd).inner
        ((hj.comp continuous_fst).clm_apply continuous_snd))
  have hin : ({p} : Set E) ×ˢ Metric.sphere (0 : E) 1 ⊆ U := by
    rintro ⟨x, d⟩ ⟨hx, hd⟩
    change x = p at hx
    subst x
    have hn : ‖d‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hd
    exact hp d (norm_pos_iff.mp (by rw [hn]; norm_num))
  obtain ⟨u,v,ho,_,h0,hv,hm⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) hu hin
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp ho _ (h0 (mem_singleton _))
  refine ⟨δ, hδ, ?_⟩
  intro z hz d hd
  have hn := norm_pos_iff.mpr hd
  let r := ‖d‖⁻¹
  have hr : 0 < r := inv_pos.mpr hn
  have hs : r • d ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact inv_mul_cancel₀ hn.ne'
  have hg := hm (a := (z, r • d)) ⟨hb hz, hv hs⟩
  change c * coneL R (r • d) < ⟪R (r • d), J z (r • d)⟫_ℝ at hg
  simp only [coneL, map_smul, real_inner_smul_left, real_inner_smul_right] at hg
  rw [mul_left_comm c r, mul_left_comm c r, mul_lt_mul_left hr,
    mul_lt_mul_left hr] at hg
  exact hg

/-- A single shift works throughout the ball, for positive, zero or
negative endpoints of the prescribed shift interval. -/
theorem exists_shift_gap {J : E → E →L[ℝ] E} {p : E} {a b : ℝ}
    (hj : Continuous J) (hs : ∀ x y : E, ⟪J p x,y⟫_ℝ = ⟪x,J p y⟫_ℝ)
    (hab : a < b) (hu : ∃ u : E, b * ‖u‖^2 < ⟪u,J p u⟫_ℝ) :
    ∃ c ∈ Set.Ioo a b, ∃ R : E →L[ℝ] E,
      (∀ x y : E, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ) ∧ (∃ u, 0 < coneL R u) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.ball p δ, ∀ d : E,
        0 < coneL R d → c * coneL R d ≤ ⟪R d, J z d⟫_ℝ := by
  let T : Module.End ℝ E := (J p).toLinearMap
  obtain ⟨c,hc,hne⟩ := (Set.Ioo_infinite hab).exists_not_mem_finite T.finite_hasEigenvalue
  let R : E →L[ℝ] E := J p - c • ContinuousLinearMap.id ℝ E
  have hR (d : E) : R d = J p d - c • d := rfl
  have hker (d : E) (hd : d ≠ 0) : R d ≠ 0 := by
    intro hz
    apply hne
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (x := d) ⟨Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp ((hR d).symm.trans hz)), hd⟩
  have hgap (d : E) (hd : d ≠ 0) : c * coneL R d < ⟪R d, J p d⟫_ℝ := by
    have hpos : 0 < ⟪R d,R d⟫_ℝ := real_inner_self_pos.mpr (hker d hd)
    have he : J p d = R d + c • d := by rw [hR, sub_add_cancel]
    rw [he, inner_add_right, real_inner_smul_right, coneL]
    exact lt_add_of_pos_left _ hpos
  obtain ⟨δ, hδ, hg⟩ := uniform_shift_gap hj hgap
  obtain ⟨u,hu⟩ := hu
  refine ⟨c, hc, R, ?_, ⟨u, ?_⟩, δ, hδ, ?_⟩
  · intro x y
    rw [hR, hR, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hs]
  · rw [coneL, hR, inner_sub_left, real_inner_smul_left, hs, real_inner_self_eq_norm_sq]
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_right hc.2.le (sq_nonneg _)).trans_lt hu)
  · intro z hz d hd
    exact (hg z hz d (by intro h; simp [h] at hd)).le

end Dynamics

#print axioms Dynamics.uniform_shift_gap
#print axioms Dynamics.exists_shift_gap
