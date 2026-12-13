import MomentRigidity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.FarGlobal

/-- The fourth harmonic in a frame with zero imaginary part. -/
structure Gauge {n : ℕ} (θ : Phase n) (α R : ℝ) : Prop where
  lo : 0 ≤ R
  hi : R ≤ 1
  real : (∑ i,Real.cos (4*(θ i-α))) = (n:ℝ)*R
  norm : orderNormSq (fun i => 4*θ i) = (n:ℝ)^2*R^2

theorem exists_gauge {n : ℕ} (hn : 0<n) (θ : Phase n) :
    ∃ α R, Gauge θ α R := by
  let φ : Phase n := fun i => 4*θ i
  let z : ℂ := ⟨cosOrder φ,sinOrder φ⟩
  let R : ℝ := ‖z‖ / (n:ℝ)
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hc : ‖z‖ * Real.cos z.arg = cosOrder φ := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * Real.sin z.arg = sinOrder φ := Complex.norm_mul_sin_arg z
  have he : (n:ℝ)*R=‖z‖ := by unfold R; field_simp
  have hp : (∑ i,Real.cos (4*(θ i-z.arg/4))) = (n:ℝ)*R := by
    simp_rw [show ∀ i, 4*(θ i-z.arg/4)=φ i-z.arg by intro i; unfold φ; ring,
      Real.cos_sub,Finset.sum_add_distrib,← Finset.sum_mul]
    change cosOrder φ*Real.cos z.arg+sinOrder φ*Real.sin z.arg=_
    rw [← hc,← hs,he]
    linear_combination ‖z‖ * Real.sin_sq_add_cos_sq z.arg
  have he' : orderNormSq φ = (n:ℝ)^2*R^2 := by
    unfold orderNormSq
    rw [← hc,← hs,← mul_pow,he]
    linear_combination ‖z‖^2 * Real.sin_sq_add_cos_sq z.arg
  have hle : (n:ℝ)*R≤(n:ℝ) := by
    rw [← hp]
    calc
      _ ≤ ∑ _ : Fin n, (1:ℝ) := Finset.sum_le_sum fun _ _ => Real.cos_le_one _
      _ = _ := by simp
  exact ⟨z.arg/4,R,by unfold R; positivity,
    le_of_mul_le_mul_left (by simpa only [mul_one] using hle) hn',hp,he'⟩

end KuramotoCore.Round12.FarGlobal

end

#print axioms KuramotoCore.Round12.FarGlobal.exists_gauge
