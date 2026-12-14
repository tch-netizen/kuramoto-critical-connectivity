import MeanZero
import InverseNull
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# Lifting horizontal null sets to all phase coordinates

For n > 0 the centering map is a surjection with a one-dimensional
kernel. Haar disintegration applies to the linear map without choosing
a normalization of either measure. The scalar in the disintegration
may be infinite, but it still annihilates a null set.
-/

noncomputable section
open MeasureTheory Set
namespace Dynamics.Quarter
variable {n : ℕ}

/-- Subtract the average and use the mean-zero Euclidean coordinates. -/
def centreMap (hn : 0 < n) : Phase n →ₗ[ℝ] H n where
  toFun θ := ofZeroSum (centre θ) (centre_sum θ hn)
  map_add' x y := by
    apply L_injective n
    rw [map_add, L_ofZeroSum, L_ofZeroSum, L_ofZeroSum]
    funext i
    simp only [centre, Pi.add_apply, Finset.sum_add_distrib, add_div]
    ring
  map_smul' a x := by
    apply L_injective n
    rw [map_smul, L_ofZeroSum, L_ofZeroSum]
    funext i
    simp only [centre, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

@[simp] theorem L_centreMap (hn : 0 < n) (θ : Phase n) :
    L n (centreMap hn θ) = centre θ := rfl

@[simp] theorem centreMap_L (hn : 0 < n) (x : H n) :
    centreMap hn (L n x) = x := by
  apply L_injective n
  rw [L_centreMap]
  funext i
  simp only [centre, sum_L, zero_div, sub_zero]

theorem centreMap_surjective (hn : 0 < n) : Function.Surjective (centreMap hn) :=
  fun x => ⟨L n x, centreMap_L hn x⟩

/-- No measurability hypothesis on A is needed. -/
theorem phase_lift_null (hn : 0 < n)
    (μ : Measure (H n)) [μ.IsAddHaarMeasure]
    (ν : Measure (Phase n)) [ν.IsAddHaarMeasure]
    {A : Set (H n)} (h : μ A = 0) :
    ν {θ : Phase n | ofZeroSum (centre θ) (centre_sum θ hn) ∈ A} = 0 := by
  obtain ⟨c, _, he⟩ := (centreMap hn).exists_map_addHaar_eq_smul_addHaar ν μ
    (centreMap_surjective hn)
  change ν (centreMap hn ⁻¹' A) = 0
  apply Measure.preimage_null_of_map_null
    (centreMap hn).continuous_of_finiteDimensional.aemeasurable
  rw [he, Measure.smul_apply, h, smul_zero]

#print axioms centreMap_surjective
#print axioms phase_lift_null

end Dynamics.Quarter
