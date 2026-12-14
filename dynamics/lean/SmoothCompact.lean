import SmoothEnergy
import PhaseLift
import Mathlib.Algebra.Order.ToIntervalMod

/-! Compact representatives for the energy and gradient along a lifted
trajectory. Reducing each phase modulo 2π and then centering preserves
the velocity itself, although the choice of representatives can jump. -/

noncomputable section
open Set Real
namespace Dynamics.Quarter

variable {n : ℕ}

theorem compact_representatives (G : Graph n) (hn : 0 < n) :
    ∃ K : Set (H n), IsCompact K ∧ ∀ x : H n, ∃ y ∈ K,
      potential G y = potential G x ∧ ‖torqueField G 0 y‖ = ‖torqueField G 0 x‖ := by
  classical
  let box : Set (Phase n) := Icc 0 (fun _ => 2 * π)
  have hbox : IsCompact box := isCompact_Icc
  refine ⟨centreMap hn '' box, hbox.image (centreMap hn).continuous_of_finiteDimensional, ?_⟩
  intro x
  have hu : 0 < 2 * π := by positivity
  let k (i : Fin n) := toIcoDiv hu 0 (L n x i)
  let v : Phase n := fun i => L n x i - (k i : ℝ) * (2 * π)
  have hv (i : Fin n) : v i ∈ Ico 0 (2 * π) := by
    simpa only [v, k, zsmul_eq_mul, zero_add] using sub_toIcoDiv_zsmul_mem_Ico hu 0 (L n x i)
  let y := centreMap hn v
  have diff (i j : Fin n) :
      L n y i - L n y j = (L n x i - L n x j) - ((k i - k j : ℤ) : ℝ) * (2 * π) := by
    unfold y
    rw [L_centreMap]
    simp only [centre, v, Int.cast_sub]
    ring
  refine ⟨y, ⟨v, ⟨fun i => (hv i).1, fun i => (hv i).2.le⟩, rfl⟩, ?_, ?_⟩
  · unfold potential energy
    apply Finset.sum_congr rfl
    intro p _
    unfold d
    rw [diff, Real.cos_sub_int_mul_two_pi]
  · suffices h : torqueField G 0 y = torqueField G 0 x by rw [h]
    apply L_injective n
    rw [L_torqueField, L_torqueField, zero_add, zero_add]
    funext i
    rw [torque_apply, torque_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [diff, Real.sin_sub_int_mul_two_pi]

#print axioms compact_representatives
end Dynamics.Quarter
