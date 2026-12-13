import OrderParameters
import Mathlib.Data.Real.Sqrt

namespace KuramotoCore

theorem sum_cosProjection {n : ℕ} (θ : Phase n) :
    (∑ i : Fin n, cosProjection θ i) = orderNormSq θ := by
  simp only [cosProjection, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold orderNormSq cosOrder sinOrder
  ring

theorem cosProjection_sub_const {n : ℕ} (θ : Phase n) (φ : ℝ) (i : Fin n) :
    cosProjection (fun j => θ j-φ) i = cosProjection θ i := by
  rw [← sum_cos_sub, ← sum_cos_sub]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  ring

theorem orderNormSq_sub_const {n : ℕ} (θ : Phase n) (φ : ℝ) :
    orderNormSq (fun i => θ i-φ) = orderNormSq θ := by
  rw [← sum_cosProjection, ← sum_cosProjection]
  apply Finset.sum_congr rfl
  intro i hi
  exact cosProjection_sub_const θ φ i

private theorem cubic_projection_identity {n : ℕ} (θ : Phase n) :
    (∑ i : Fin n, cosProjection θ i*Real.cos (θ i)^2) =
      (3*(cosOrder θ)^2+(sinOrder θ)^2+
        cosOrder θ*cosOrder (fun i => 3*θ i)+sinOrder θ*sinOrder (fun i => 3*θ i))/4 := by
  have he (i : Fin n) : cosProjection θ i*Real.cos (θ i)^2 =
      (3*cosOrder θ*Real.cos (θ i)+sinOrder θ*Real.sin (θ i)+
        cosOrder θ*Real.cos (3*θ i)+sinOrder θ*Real.sin (3*θ i))/4 := by
    rw [Real.cos_three_mul, Real.sin_three_mul]
    unfold cosProjection
    linear_combination (sinOrder θ*Real.sin (θ i))*(Real.sin_sq_add_cos_sq (θ i))
  simp_rw [he]
  rw [← Finset.sum_div]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold cosOrder sinOrder
  ring

private theorem cubic_projection_upper_zero {n : ℕ} (θ : Phase n) :
    (∑ i : Fin n, cosProjection θ i*Real.cos (θ i)^2) ≤
      (3*orderNormSq θ+Real.sqrt (orderNormSq θ*orderNormSq (fun i => 3*θ i)))/4 := by
  have hcross : cosOrder θ*cosOrder (fun i => 3*θ i)+sinOrder θ*sinOrder (fun i => 3*θ i) ≤
      Real.sqrt (orderNormSq θ*orderNormSq (fun i => 3*θ i)) := by
    apply Real.le_sqrt_of_sq_le
    unfold orderNormSq
    nlinarith [sq_nonneg (cosOrder θ*sinOrder (fun i => 3*θ i)-
      sinOrder θ*cosOrder (fun i => 3*θ i))]
  rw [cubic_projection_identity]
  have hm : orderNormSq θ = (cosOrder θ)^2+(sinOrder θ)^2 := rfl
  nlinarith [sq_nonneg (sinOrder θ)]

/-- A rotated cosine-square test is controlled by the first and third
Fourier moments. This is an algebraic inequality for arbitrary phases. -/
theorem principal_harmonic_cubic_upper {n : ℕ} (θ : Phase n) (φ : ℝ) :
    (∑ i : Fin n, cosProjection θ i*Real.cos (θ i-φ)^2) ≤
      (3*orderNormSq θ+Real.sqrt (orderNormSq θ*orderNormSq (fun i => 3*θ i)))/4 := by
  have hh := cubic_projection_upper_zero (fun i => θ i-φ)
  have hthree : orderNormSq (fun i => 3*(θ i-φ)) = orderNormSq (fun i => 3*θ i) := by
    have he : (fun i => 3*(θ i-φ)) = (fun i => 3*θ i-3*φ) := by
      funext i
      ring
    rw [he, orderNormSq_sub_const]
  rw [orderNormSq_sub_const, hthree] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [cosProjection_sub_const]

#print axioms orderNormSq_sub_const
#print axioms principal_harmonic_cubic_upper
end KuramotoCore
