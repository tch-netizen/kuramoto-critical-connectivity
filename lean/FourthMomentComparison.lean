import FourthMomentConcentration
import MomentRigidity

namespace KuramotoCore

theorem localMinimum_fourth_moment_old_weights {n : ℕ} (hn : 2 ≤ n)
    (G : Graph n) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/32)
    (hG : (3/4 : ℝ)-η ≤ connectivity G) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ) :
    (n : ℝ)^2-orderNormSq (fun i => 4*θ i) +
      72*orderNormSq (fun i => 2*θ i) + 16*orderNormSq (fun i => 3*θ i) ≤
      (448*η+640*η^2)*(n : ℝ)^2 := by
  have hh := localMinimum_fourth_moment_concentration hn G η hη0 hη1 hG h hns
  have hu := orderNormSq_le_card_sq (fun i => 4*θ i)
  nlinarith

theorem localMinimum_fourth_moment_old_weights_468 {n : ℕ} (hn : 2 ≤ n)
    (G : Graph n) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/32)
    (hG : (3/4 : ℝ)-η ≤ connectivity G) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ) :
    (n : ℝ)^2-orderNormSq (fun i => 4*θ i) +
      72*orderNormSq (fun i => 2*θ i) + 16*orderNormSq (fun i => 3*θ i) ≤
      468*η*(n : ℝ)^2 := by
  have hh := localMinimum_fourth_moment_old_weights hn G η hη0 hη1 hG h hns
  have hp := mul_nonneg hη0 (sub_nonneg.mpr hη1)
  have he : 448*η+640*η^2 ≤ 468*η := by nlinarith
  exact hh.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))

#print axioms localMinimum_fourth_moment_old_weights
#print axioms localMinimum_fourth_moment_old_weights_468
end KuramotoCore
