import ConvergenceBounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tail-length estimate for dissipative curves

A scalar comparison function bounds displacement by the drop in
the desingularized energy. When the energy gap first reaches zero,
its right derivative and the velocity both vanish. This handles the
singularity of the fractional power at zero without differentiating it.
-/

open Set Filter Topology

namespace Dynamics.Convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem power_bound {b d m : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hm : 0 ≤ m) (h : b * d ^ (1-b) ≤ m) :
    m ≤ -(-m ^ 2 * b * d ^ (b-1)) / b ^ 2 := by
  have h1 : b ≤ m * d ^ (b-1) := by
    rw [show b - 1 = -(1 - b) by ring, Real.rpow_neg hd.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hd _)).mpr h
  apply (le_div_iff₀ (sq_pos_of_pos hb)).mpr
  calc
    m * b ^ 2 = (m * b) * b := by ring
    _ ≤ m * b * (m * d ^ (b-1)) := mul_le_mul_of_nonneg_left h1 (mul_nonneg hm hb.le)
    _ = _ := by ring

theorem tail_bound {X v : ℝ → E} {W : ℝ → ℝ} {b s u : ℝ}
    (hb : 0 < b) (hs : 0 ≤ s) (hu : s ≤ u)
    (hX : ∀ t : ℝ, 0 ≤ t → HasDerivAt X (v t) t)
    (hW : ∀ t : ℝ, 0 ≤ t → HasDerivAt W (-‖v t‖ ^ 2) t)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ W t)
    (hanti : AntitoneOn W (Ici 0))
    (hgrad : ∀ t : ℝ, s ≤ t → 0 < W t → b * W t ^ (1-b) ≤ ‖v t‖) :
    dist (X u) (X s) ≤ (W s ^ b - W u ^ b) / b^2 := by
  let B := fun t => (W s ^ b - W t ^ b) / b^2
  let B' := fun t => -(-‖v t‖ ^ 2 * b * W t ^ (b-1)) / b^2
  have hB (t : ℝ) (ht : s ≤ t) : HasDerivWithinAt B (B' t) (Ici t) t ∧ ‖v t‖ ≤ B' t := by
    have ht0 := hs.trans ht
    rcases (hpos t ht0).eq_or_lt with hzero | hplus
    · have hflat (x : ℝ) (hx : x ∈ Ici t) : W x = 0 :=
        le_antisymm ((hanti ht0 (ht0.trans hx) hx).trans hzero.ge) (hpos x (ht0.trans hx))
      have hw : HasDerivWithinAt W 0 (Ici t) t :=
        (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr_of_mem hflat left_mem_Ici
      have hv : ‖v t‖ = 0 := by
        have hh := (uniqueDiffOn_Ici t t left_mem_Ici).eq_deriv _
          (hW t ht0).hasDerivWithinAt hw
        simpa using hh
      have he : B' t = 0 := by simp [B', hv]
      rw [he,hv]
      refine ⟨?_,le_rfl⟩
      apply (hasDerivAt_const t (B t)).hasDerivWithinAt.congr_of_mem _ left_mem_Ici
      intro x hx
      dsimp only [B]
      rw [hflat x hx,hzero]
    · exact ⟨((((hW t ht0).rpow_const (p := b) (Or.inl hplus.ne')).const_sub
          (W s ^ b)).div_const (b ^ 2)).hasDerivWithinAt,
        power_bound hb hplus (norm_nonneg _) (hgrad t ht hplus)⟩
  have hc : ContinuousOn B (Icc s u) := by
    intro t ht
    exact ((continuousAt_const.sub ((hW t (hs.trans ht.1)).continuousAt.rpow_const
      (Or.inr hb.le))).div_const (b^2)).continuousWithinAt
  have hdf (t : ℝ) (ht : s ≤ t) : HasDerivAt (fun r => X r - X s) (v t) t :=
    (hX t (hs.trans ht)).sub_const _
  rw [dist_eq_norm]
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun t ht => (hdf t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hdf t ht.1).hasDerivWithinAt) (by simp [B]) hc
    (fun t ht => (hB t ht.1).1) (fun t ht => (hB t ht.1).2) (right_mem_Icc.mpr hu)

end Dynamics.Convergence
