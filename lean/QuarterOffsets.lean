import QuarterTrial
import QuarterCenter
import QuarterSupport
import Mathlib.Algebra.Order.ToIntervalMod

open scoped BigOperators

namespace KuramotoCore.Round12.QuarterOffsets

/-- Every real phase has a four-corner representation with a bounded offset.
The integer lift keeps the statement exact for arbitrary real representatives. -/
theorem exists_decomposition {n : ℕ} (θ : Phase n) (α : ℝ) :
    ∃ j : Fin n → Fin 4, ∃ m : Fin n → ℤ, ∃ u : Phase n,
      (∀ a, |u a| ≤ Real.pi/4) ∧
      (∀ a, θ a = α + QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ)) := by
  have hp : (0 : ℝ) < Real.pi/2 := by positivity
  let u : Phase n := fun a => toIcoMod hp (-Real.pi/4) (θ a-α)
  let k : Fin n → ℤ := fun a => toIcoDiv hp (-Real.pi/4) (θ a-α)
  let j : Fin n → Fin 4 := fun a => ⟨(k a % 4).toNat, by
    have h0 := Int.emod_nonneg (k a) (show (4 : ℤ) ≠ 0 by norm_num)
    have h4 := Int.emod_lt_of_pos (k a) (show (0 : ℤ) < 4 by norm_num)
    omega⟩
  refine ⟨j, fun a => k a/4, u, ?_, ?_⟩
  · intro a
    have hu := toIcoMod_mem_Ico hp (-Real.pi/4) (θ a-α)
    apply abs_le.mpr
    dsimp [u]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · intro a
    have hr : ((j a).val : ℤ) = k a % 4 :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
    have hk : k a = ((j a).val : ℤ)+4*(k a/4) := by omega
    have hkR : (k a : ℝ) = ((j a).val : ℝ)+4*((k a/4 : ℤ) : ℝ) := by
      exact_mod_cast hk
    have he : θ a-α-u a = (k a : ℝ)*(Real.pi/2) := by
      simpa only [u, k, zsmul_eq_mul] using
        self_sub_toIcoMod hp (-Real.pi/4) (θ a-α)
    rw [hkR] at he
    unfold QuarterSupport.angle
    linarith

theorem fourth_trig_of_decomposition {n : ℕ} (θ : Phase n) (α : ℝ)
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a, θ a = α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (a : Fin n) :
    Real.cos (4*(θ a-α)) = Real.cos (4*u a) ∧
    Real.sin (4*(θ a-α)) = Real.sin (4*u a) := by
  have he : 4*(θ a-α) = 4*u a+(((j a).val : ℤ)+4*m a : ℤ)*(2*Real.pi) := by
    rw [hθ a]
    unfold QuarterSupport.angle
    push_cast
    ring
  rw [he, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  exact ⟨rfl,rfl⟩

/-- Alignment controls both the cosine and sine of the fourth harmonic. -/
theorem exists_fourth_aligned_full {n : ℕ} (θ : Phase n) :
    ∃ α : ℝ,
      (∑ a, Real.cos (4*(θ a-α))) = Real.sqrt (orderNormSq (fun a => 4*θ a)) ∧
      (∑ a, Real.sin (4*(θ a-α))) = 0 := by
  let z : ℂ := ⟨cosOrder (fun a => 4*θ a),sinOrder (fun a => 4*θ a)⟩
  have hc : ‖z‖*Real.cos (Complex.arg z) = cosOrder (fun a => 4*θ a) :=
    Complex.norm_mul_cos_arg z
  have hs : ‖z‖*Real.sin (Complex.arg z) = sinOrder (fun a => 4*θ a) :=
    Complex.norm_mul_sin_arg z
  refine ⟨Complex.arg z/4, ?_, ?_⟩
  · rw [QuarterCenter.fourth_projection,
      show 4*(Complex.arg z/4)=Complex.arg z by ring]
    calc
      _ = ‖z‖*(Real.sin (Complex.arg z)^2+Real.cos (Complex.arg z)^2) := by
        rw [← hc,← hs]
        ring
      _ = ‖z‖ := by rw [Real.sin_sq_add_cos_sq,mul_one]
      _ = _ := by simp [Complex.norm_def,Complex.normSq_apply,z,orderNormSq,pow_two]
  · simp_rw [mul_sub,show 4*(Complex.arg z/4)=Complex.arg z by ring,Real.sin_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul]
    change sinOrder (fun a => 4*θ a)*Real.cos (Complex.arg z)-
      cosOrder (fun a => 4*θ a)*Real.sin (Complex.arg z)=0
    rw [← hc,← hs]
    ring

/-- Exact offset energy identity, without a graph or stability assumption. -/
theorem offset_sine_square_sum {n : ℕ} (u : Phase n) (r : ℝ)
    (hcos : (∑ a, Real.cos (4*u a)) = r) :
    (∑ a, (Real.sin (2*u a))^2) = ((n : ℝ)-r)/2 := by
  have he (a : Fin n) : (Real.sin (2*u a))^2 = (1-Real.cos (4*u a))/2 := by
    rw [show 4*u a=2*(2*u a) by ring,Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (2*u a)]
  simp_rw [he]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,hcos]
  simp

/-- A fourth-moment-aligned, exact four-group decomposition exists for every
finite phase configuration. This is the physical input for the near-square trial. -/
theorem exists_aligned_decomposition {n : ℕ} (θ : Phase n) :
    ∃ α : ℝ, ∃ j : Fin n → Fin 4, ∃ m : Fin n → ℤ, ∃ u : Phase n,
      (∀ a, |u a| ≤ Real.pi/4) ∧
      (∀ a, θ a = α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ)) ∧
      (∑ a, Real.sin (4*u a)) = 0 ∧
      (∑ a, (Real.sin (2*u a))^2) =
        ((n : ℝ)-Real.sqrt (orderNormSq (fun a => 4*θ a)))/2 := by
  obtain ⟨α,hc,hs⟩ := exists_fourth_aligned_full θ
  obtain ⟨j,m,u,hu,hθ⟩ := exists_decomposition θ α
  have htr := fourth_trig_of_decomposition θ α j m u hθ
  refine ⟨α,j,m,u,hu,hθ,?_,?_⟩
  · simpa only [(htr _).2] using hs
  · apply offset_sine_square_sum
    simpa only [(htr _).1] using hc

end KuramotoCore.Round12.QuarterOffsets

#print axioms KuramotoCore.Round12.QuarterOffsets.exists_decomposition
#print axioms KuramotoCore.Round12.QuarterOffsets.exists_fourth_aligned_full
#print axioms KuramotoCore.Round12.QuarterOffsets.exists_aligned_decomposition
