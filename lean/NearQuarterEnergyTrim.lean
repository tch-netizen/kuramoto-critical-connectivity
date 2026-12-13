import NearQuarterParentGeometry

open scoped BigOperators

namespace KuramotoCore.Round12.TinyTrial

theorem variance_finset_of_uniform {n : ℕ} (B : Finset (Fin n)) (u : Phase n)
    (ε : ℝ) (hε : 0≤ε) (hu : ∀ a,|u a|≤ε) :
    variance B u≤ε^2*(B.card : ℝ) := by
  unfold variance
  calc
    _ ≤ ∑ _a ∈ B,ε^2 := by
      apply Finset.sum_le_sum
      intro a _ha
      have hh := (sq_le_sq₀ (abs_nonneg (u a)) hε).mpr (hu a)
      simpa only [sq_abs] using hh
    _ = _ := by simp; ring

theorem variance_split {n : ℕ} (B : Finset (Fin n)) (u : Phase n) :
    variance B u+variance (outside B) u=variance Finset.univ u :=
  sum_main_add_outside B (fun a => (u a)^2)

/-- The precise opposite-edge bound controls trimmed cardinality by the
actual phase energy, rather than only the worst-case uniform radius. -/
theorem localMinimum_goodSet_card_energy {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hu : ∀ a,|u a|≤1/50) :
    ε*((outside (oppositeGoodSet G j ε)).card : ℝ)≤3*variance Finset.univ u := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hmark := finite_markov_bound (fullOppositeRow G j) (fullOppositeRow_nonneg G j) (ε*(n : ℝ))
  have hsum : (∑ a,fullOppositeRow G j a)=oppositeCount G Finset.univ j := rfl
  rw [hsum,← oppositeGoodSet_outside] at hmark
  have hO := localMinimum_oppositeCount_le_variance G h α j m u hθ hu
  apply (mul_le_mul_left hnR).mp
  nlinarith only [hmark,hO]

/-- The finite trim preserves all but3ε of the squared phase norm, even when
the profile is concentrated on a very small number of vertices. -/
theorem localMinimum_goodSet_energy {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0≤ε) (hsmall : ε≤1/50) (hu : ∀ a,|u a|≤ε) :
    variance (outside (oppositeGoodSet G j ε)) u≤3*ε*variance Finset.univ u ∧
    (1-3*ε)*variance Finset.univ u≤variance (oppositeGoodSet G j ε) u := by
  have hb := localMinimum_goodSet_card_energy hn G h α j m u hθ ε (fun a => (hu a).trans hsmall)
  have hV := variance_finset_of_uniform (outside (oppositeGoodSet G j ε)) u ε hε hu
  have hm := mul_le_mul_of_nonneg_left hb hε
  have hs := variance_split (oppositeGoodSet G j ε) u
  constructor <;> nlinarith only [hV,hm,hs]

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.localMinimum_goodSet_energy
