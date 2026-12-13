import KuramotoCore
import Mathlib.Tactic

open scoped BigOperators Topology
open Filter

namespace KuramotoCore.PhaseSymmetries

variable {n : ℕ}

noncomputable def integerShift (θ : Phase n) (k : Fin n → ℤ) : Phase n :=
  fun i => θ i + (2 * Real.pi) * (k i : ℝ)

noncomputable def rotate (θ : Phase n) (c : ℝ) : Phase n := fun i => θ i + c

theorem energy_integerShift (G : Graph n) (θ : Phase n) (k : Fin n → ℤ) :
    energy G (integerShift θ k) = energy G θ := by
  classical
  unfold energy
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs
  · have he : integerShift θ k i - integerShift θ k j =
        (θ i - θ j) + ((k i - k j : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [integerShift, Int.cast_sub]
      ring
    rw [he, Real.cos_add_int_mul_two_pi]
  · rfl

theorem energy_rotate (G : Graph n) (θ : Phase n) (c : ℝ) :
    energy G (rotate θ c) = energy G θ := by
  classical
  unfold energy
  simp only [rotate, add_sub_add_right_eq_sub]

/-- A continuous translation preserving the energy preserves ordinary local minima. -/
theorem localMinimum_translation_iff (G : Graph n) (θ δ : Phase n)
    (hinvariant : ∀ ψ : Phase n, energy G (fun i => ψ i + δ i) = energy G ψ) :
    IsLocalMinimum G (fun i => θ i + δ i) ↔ IsLocalMinimum G θ := by
  have hplus : Continuous (fun ψ : Phase n => fun i => ψ i + δ i) := by fun_prop
  have hminus : Continuous (fun ψ : Phase n => fun i => ψ i - δ i) := by fun_prop
  constructor
  · intro h
    have ht := hplus.tendsto θ |>.eventually h
    change ∀ᶠ ψ in 𝓝 θ, energy G θ ≤ energy G ψ
    filter_upwards [ht] with ψ hψ
    simpa only [hinvariant] using hψ
  · intro h
    have ht : Tendsto (fun ψ : Phase n => fun i => ψ i - δ i)
        (𝓝 (fun i => θ i + δ i)) (𝓝 θ) := by
      simpa only [add_sub_cancel_right] using hminus.tendsto (fun i => θ i + δ i)
    have he := ht.eventually h
    change ∀ᶠ ψ in 𝓝 (fun i => θ i + δ i),
      energy G (fun i => θ i + δ i) ≤ energy G ψ
    filter_upwards [he] with ψ hψ
    calc
      energy G (fun i => θ i + δ i) = energy G θ := hinvariant θ
      _ ≤ energy G (fun i => ψ i - δ i) := hψ
      _ = energy G ψ := by
        simpa only [sub_add_cancel] using (hinvariant (fun i => ψ i - δ i)).symm

theorem localMinimum_integerShift_iff (G : Graph n) (θ : Phase n) (k : Fin n → ℤ) :
    IsLocalMinimum G (integerShift θ k) ↔ IsLocalMinimum G θ :=
  localMinimum_translation_iff G θ (fun i => (2 * Real.pi) * (k i : ℝ))
    (fun ψ => energy_integerShift G ψ k)

theorem localMinimum_rotate_iff (G : Graph n) (θ : Phase n) (c : ℝ) :
    IsLocalMinimum G (rotate θ c) ↔ IsLocalMinimum G θ :=
  localMinimum_translation_iff G θ (fun _ => c) (fun ψ => energy_rotate G ψ c)

end KuramotoCore.PhaseSymmetries

#print axioms KuramotoCore.PhaseSymmetries.localMinimum_integerShift_iff
#print axioms KuramotoCore.PhaseSymmetries.localMinimum_rotate_iff
