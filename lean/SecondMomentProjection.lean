import OrderParameters

namespace KuramotoCore

noncomputable def secondNorm {n : ℕ} (θ : Phase n) : ℝ :=
  Real.sqrt (orderNormSq (fun i => 2 * θ i))

theorem orderNormSq_nonneg {n : ℕ} (θ : Phase n) : 0 ≤ orderNormSq θ := by
  unfold orderNormSq
  positivity

theorem secondNorm_nonneg {n : ℕ} (θ : Phase n) : 0 ≤ secondNorm θ :=
  Real.sqrt_nonneg _

theorem secondNorm_sq {n : ℕ} (θ : Phase n) :
    secondNorm θ ^ 2 = orderNormSq (fun i => 2 * θ i) := by
  exact Real.sq_sqrt (orderNormSq_nonneg _)

private theorem dot_le_norm_product (a b c d U V : ℝ)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hab : a^2 + b^2 = U^2) (hcd : c^2 + d^2 = V^2) :
    a*c + b*d ≤ U*V := by
  have hid : (a*c+b*d)^2 + (a*d-b*c)^2 = (a^2+b^2)*(c^2+d^2) := by ring
  rw [hab, hcd] at hid
  have hUV := mul_nonneg hU hV
  nlinarith [sq_nonneg (a*d-b*c)]

theorem transverse_square_sum_lower {n : ℕ} (θ : Phase n) :
    ((n : ℝ) - secondNorm θ) * orderNormSq θ / 2 ≤
      ∑ i : Fin n, sinProjection θ i ^ 2 := by
  let C := cosOrder θ
  let S := sinOrder θ
  let A := C^2-S^2
  let B := 2*C*S
  let C2 := cosOrder (fun i => 2*θ i)
  let S2 := sinOrder (fun i => 2*θ i)
  have hab : A^2+B^2 = orderNormSq θ ^ 2 := by dsimp [A,B,C,S,orderNormSq]; ring
  have hcd : C2^2+S2^2 = secondNorm θ ^ 2 := by
    rw [secondNorm_sq]
    rfl
  have hdot := dot_le_norm_product A B C2 S2 (orderNormSq θ) (secondNorm θ)
    (orderNormSq_nonneg θ) (secondNorm_nonneg θ) hab hcd
  have hi (i : Fin n) : 2 * sinProjection θ i ^ 2 =
      orderNormSq θ - A * Real.cos (2*θ i) - B * Real.sin (2*θ i) := by
    have hcos : Real.cos (2*θ i) = Real.cos (θ i)^2 - Real.sin (θ i)^2 := by
      rw [Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (θ i)]
    rw [hcos, Real.sin_two_mul]
    calc
      _ = orderNormSq θ * (Real.sin (θ i)^2+Real.cos (θ i)^2) -
          A * (Real.cos (θ i)^2-Real.sin (θ i)^2) -
          B * (2 * Real.sin (θ i) * Real.cos (θ i)) := by
        dsimp [sinProjection, orderNormSq,A,B,C,S]; ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hs := congrArg (fun f : Fin n → ℝ => ∑ i, f i) (funext hi)
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  change 2 * (∑ i : Fin n, sinProjection θ i ^ 2) =
    (n : ℝ) * orderNormSq θ - A*C2 - B*S2 at hs
  nlinarith

#print axioms secondNorm_sq
#print axioms transverse_square_sum_lower

end KuramotoCore
