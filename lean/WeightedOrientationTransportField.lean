import WeightedOrientationTransportHarmonics
import ProjectiveNecessity

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.Transport

open PhysicalDual

def weight (x : ℝ) := (1 - 46677/100000*Real.cos x)/2
def force (x : ℝ) := -(44533/100000)*Real.sin x

def trial (x : ℝ) : Fin 4 → ℝ :=
  ![Real.sqrt (63879/200000)*(Real.cos x-9582/21293*Real.cos (2*x)),
    Real.sqrt (63879/200000)*(Real.sin x-9582/21293*Real.sin (2*x)),
    Real.sqrt (321471/4258600000)*Real.cos (2*x),
    Real.sqrt (321471/4258600000)*Real.sin (2*x)]

theorem weight_nonneg (x : ℝ) : 0 ≤ weight x := by
  unfold weight
  linarith only [Real.cos_le_one x]

theorem sum_weight {n : ℕ} (θ : Phase n) :
    2*(∑ i,weight (θ i)) = (n:ℝ)-46677/100000*cosOrder θ := by
  simp only [weight,cosOrder,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem torque_one (x y : ℝ) :
    (Real.sin x-Real.sin y)*Real.sin (x-y) = 2*meanCos x y*(1-Real.cos (x-y)) := by
  have h := torque_mix 1 x y
  have h0 : mix 0 (-1) x y = meanCos x y := by
    simp only [mix,zero_mul,neg_one_mul,zero_sub,sub_zero,neg_neg,Real.cos_neg,meanCos]
    ring
  have h2 : mix 2 1 x y = mix 1 2 x y := by unfold mix; ring
  rw [one_mul,one_mul,sub_self,show (1:ℝ)+1=2 by norm_num,h0,h2,mix_one_two] at h
  linarith only [h]

theorem cross_one_two (x y : ℝ) :
    (Real.cos x-Real.cos y)*(Real.cos (2*x)-Real.cos (2*y)) +
    (Real.sin x-Real.sin y)*(Real.sin (2*x)-Real.sin (2*y)) =
      4*meanCos x y*(1-Real.cos (x-y)) := by
  have h := cross_chord 1 2 x y
  rw [one_mul,one_mul,show (1:ℝ)-2= -1 by norm_num,neg_one_mul,neg_one_mul,
      Real.cos_neg,Real.cos_neg,mix_one_two] at h
  unfold meanCos at *
  linarith only [h]

theorem trial_gram (x y : ℝ) :
    (∑ k, (trial x k-trial y k)^2) =
      63879/200000*((Real.cos x-Real.cos y)^2+(Real.sin x-Real.sin y)^2) +
      12951/200000*((Real.cos (2*x)-Real.cos (2*y))^2+
        (Real.sin (2*x)-Real.sin (2*y))^2) -
      28746/100000*((Real.cos x-Real.cos y)*(Real.cos (2*x)-Real.cos (2*y)) +
        (Real.sin x-Real.sin y)*(Real.sin (2*x)-Real.sin (2*y))) := by
  calc
    _ = (Real.sqrt (63879/200000))^2*
        (((Real.cos x-Real.cos y)-9582/21293*(Real.cos (2*x)-Real.cos (2*y)))^2+
        ((Real.sin x-Real.sin y)-9582/21293*(Real.sin (2*x)-Real.sin (2*y)))^2) +
        (Real.sqrt (321471/4258600000))^2*
        ((Real.cos (2*x)-Real.cos (2*y))^2+(Real.sin (2*x)-Real.sin (2*y))^2) := by
      simp [trial,Fin.sum_univ_succ]
      ring
    _ = _ := by
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 63879/200000),
          Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 321471/4258600000)]
      ring

theorem field_identity (x y : ℝ) :
    weight x + weight y + (force x-force y)*Real.sin (x-y) +
    Real.cos (x-y)*(∑ k, (trial x k-trial y k)^2) =
      K (Real.cos (x-y)) (meanCos x y) := by
  rw [trial_gram,circle_chord_sq,circle_chord_sq,cross_one_two,
    show 2*x-2*y = 2*(x-y) by ring,Real.cos_two_mul (x-y)]
  unfold K weight force
  have ht := torque_one x y
  unfold meanCos at *
  linarith only [ht]

/-- A common rotation can be absorbed entirely into the chosen test fields. -/
theorem physical_test {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ) (d : ℝ)
    (hd : ∀ i,d ≤ (G.degree i:ℝ)+1) (φ : ℝ) :
    let ψ : Phase n := fun i => θ i-φ
    d*((n:ℝ)-46677/100000*cosOrder ψ) ≤
      (∑ i,∑ j,Q (Real.cos (ψ i-ψ j)) (meanCos (ψ i) (ψ j))) := by
  let ψ : Phase n := fun i => θ i-φ
  have hkernel (i j : Fin n) :
      kernel θ (fun i => weight (ψ i)) (fun i => force (ψ i))
        (fun k i => trial (ψ i) k) i j = K (Real.cos (ψ i-ψ j)) (meanCos (ψ i) (ψ j)) := by
    have he : θ i-θ j = ψ i-ψ j := by unfold ψ; ring
    unfold kernel
    rw [he,← Finset.mul_sum]
    exact field_identity _ _
  have ht := localMinimum_dual_envelope G h (fun i => weight (ψ i))
    (fun i => force (ψ i)) (fun k i => trial (ψ i) k) d (fun i => weight_nonneg _) hd
    (fun i j => Q (Real.cos (ψ i-ψ j)) (meanCos (ψ i) (ψ j)))
    (fun i j => (Q_physical (ψ i) (ψ j)).1) (fun i j => by
      rw [hkernel]
      exact (Q_physical _ _).2)
  rw [mul_comm 2 d, mul_assoc, sum_weight] at ht
  exact ht

end KuramotoCore.Round12.Transport

end

#print axioms KuramotoCore.Round12.Transport.field_identity
#print axioms KuramotoCore.Round12.Transport.physical_test
