import ConeCover
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Pulling null sets back by finite flow times

Only differentiability of the backward map on the range of the forward
map is necessary. In particular, the null set need not be measurable.
-/

open MeasureTheory Set
namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem null_preimage_of_left_inverse {f g : E → E}
    (left : Function.LeftInverse g f)
    (diff : DifferentiableOn ℝ g (range f))
    {A : Set E} (hA : μ A = 0) : μ (f ⁻¹' A) = 0 := by
  have hd : DifferentiableOn ℝ g (A ∩ range f) := diff.mono inter_subset_right
  have hn : μ (A ∩ range f) = 0 := measure_mono_null inter_subset_left hA
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hd hn)
  intro x hx
  exact ⟨f x, ⟨hx, ⟨x,rfl⟩⟩, left x⟩

theorem nullPullbacks_of_inverse (φ : ℝ → E → E)
    (left : ∀ N : ℕ, Function.LeftInverse (φ (-(N : ℝ))) (φ (N : ℝ)))
    (diff : ∀ N : ℕ, Differentiable ℝ (φ (-(N : ℝ)))) :
    NullPullbacks μ φ := by
  intro N A hA
  exact null_preimage_of_left_inverse μ (left N) (diff N).differentiableOn hA

/-- A global differentiable flow has the null-preimage property. -/
theorem nullPullbacks_of_flow (φ : ℝ → E → E)
    (init : ∀ x, φ 0 x = x)
    (law : ∀ s t x, φ s (φ t x) = φ (s+t) x)
    (diff : ∀ t, Differentiable ℝ (φ t)) : NullPullbacks μ φ := by
  apply nullPullbacks_of_inverse μ φ _ (fun _ => diff _)
  intro N x
  rw [law, neg_add_cancel, init]

/-- A forward semiflow needs only a single differentiable left inverse
at time one. This avoids assuming a group law at negative times. -/
theorem nullPullbacks_of_unit (φ : ℝ → E → E)
    (init : ∀ x, φ 0 x = x) (law : ForwardLaw φ)
    {g : E → E} (left : Function.LeftInverse g (φ 1))
    (diff : DifferentiableOn ℝ g (range (φ 1))) :
    NullPullbacks μ φ := by
  intro N A hA
  induction N generalizing A with
  | zero =>
    have h : φ 0 = id := funext init
    simpa only [Nat.cast_zero, h, preimage_id] using hA
  | succ N ih =>
    have he : φ ((N.succ : ℕ) : ℝ) = φ 1 ∘ φ (N : ℝ) := by
      funext x
      rw [Nat.cast_succ, add_comm, Function.comp_apply,
        law 1 (N : ℝ) zero_le_one (Nat.cast_nonneg _)]
    rw [he, preimage_comp]
    exact ih _ (null_preimage_of_left_inverse μ left diff hA)

#print axioms null_preimage_of_left_inverse
#print axioms nullPullbacks_of_inverse
#print axioms nullPullbacks_of_flow
#print axioms nullPullbacks_of_unit

end Dynamics
