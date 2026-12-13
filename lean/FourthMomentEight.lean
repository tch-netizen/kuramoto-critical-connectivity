import FourthMomentSix

namespace KuramotoCore

noncomputable def eighthClip (c : ℝ) : ℝ := sixthClip c-c^2*(1-c^2)^3/16

theorem eighthClip_ge_kernel (c : ℝ) :
    2*c*(1-c) ≤ eighthClip c := by
  have he : eighthClip c-2*c*(1-c) = c^2*(1-c)^4*((c+2)^2+1)/16 := by
    unfold eighthClip sixthClip
    ring
  have hp := mul_nonneg (mul_nonneg (sq_nonneg c) (pow_nonneg (sq_nonneg (1-c)) 2))
    (show 0 ≤ (c+2)^2+1 by positivity)
  have hh : 0 ≤ c^2*(1-c)^4*((c+2)^2+1) := by nlinarith [hp]
  linarith

theorem eighthClip_ge_neg_two (c : ℝ) (hc0 : -1 ≤ c) (hc1 : c ≤ 1) :
    -2 ≤ eighthClip c := by
  have hc2 : c^2 ≤ 1 := by nlinarith
  have ht : c^2*(3-c^2) ≤ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-c^2 by linarith) (show 0 ≤ 2-c^2 by linarith)]
  have hm := mul_le_mul_of_nonneg_right ht (sq_nonneg (1-c))
  have hbase : 0 ≤ (c-2)^2/2-c^2*(1-c)^2*(3-c^2)/16 := by
    nlinarith [sq_nonneg (1-c)]
  have he : eighthClip c+2 =
      (c+1)^2*((c-2)^2/2-c^2*(1-c)^2*(3-c^2)/16) := by
    unfold eighthClip sixthClip
    ring
  have hp := mul_nonneg (sq_nonneg (c+1)) hbase
  rw [← he] at hp
  linarith

theorem eighthClip_le_sixthClip (c : ℝ) (hc0 : -1 ≤ c) (hc1 : c ≤ 1) :
    eighthClip c ≤ sixthClip c := by
  have hc2 : c^2 ≤ 1 := by nlinarith
  have hp := mul_nonneg (sq_nonneg c) (pow_nonneg (sub_nonneg.mpr hc2) 3)
  unfold eighthClip
  nlinarith

theorem eighthClip_fourier (d : ℝ) :
    eighthClip (Real.cos d) = -1173/2048 + (5/4)*Real.cos d -
      (253/512)*Real.cos (2*d) - (1/4)*Real.cos (3*d) +
      (37/512)*Real.cos (4*d) - (3/512)*Real.cos (6*d) +
      (1/2048)*Real.cos (8*d) := by
  have h4 : Real.cos (4*d) = 8*Real.cos d ^4 - 8*Real.cos d ^2 + 1 := by
    rw [show 4*d = 2*(2*d) by ring, Real.cos_two_mul, Real.cos_two_mul]
    ring
  have h6 : Real.cos (6*d) = 32*Real.cos d ^6-48*Real.cos d ^4+
      18*Real.cos d ^2-1 := by
    rw [show 6*d = 3*(2*d) by ring, Real.cos_three_mul, Real.cos_two_mul]
    ring
  have h8 : Real.cos (8*d) = 128*Real.cos d ^8-256*Real.cos d ^6+
      160*Real.cos d ^4-32*Real.cos d ^2+1 := by
    rw [show 8*d = 2*(4*d) by ring, Real.cos_two_mul, h4]
    ring
  rw [h8, h6, h4, Real.cos_three_mul, Real.cos_two_mul]
  unfold eighthClip sixthClip
  ring

theorem eighthClip_sum {n : ℕ} (θ : Phase n) :
    (∑ i : Fin n, ∑ j : Fin n, eighthClip (Real.cos (θ i-θ j))) =
      (-1173/2048)*(n : ℝ)^2 + (5/4)*orderNormSq θ -
      (253/512)*orderNormSq (fun i => 2*θ i) - (1/4)*orderNormSq (fun i => 3*θ i) +
      (37/512)*orderNormSq (fun i => 4*θ i) - (3/512)*orderNormSq (fun i => 6*θ i) +
      (1/2048)*orderNormSq (fun i => 8*θ i) := by
  simp_rw [eighthClip_fourier, mul_sub]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_cos_sub_all θ, sum_cos_sub_all (fun i => 2*θ i),
    sum_cos_sub_all (fun i => 3*θ i), sum_cos_sub_all (fun i => 4*θ i),
    sum_cos_sub_all (fun i => 6*θ i), sum_cos_sub_all (fun i => 8*θ i)]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

theorem localMinimum_eighthClip_missing_bound {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (q : ℝ) (hmiss : ∀ i, missingCount G i ≤ q) :
    (37/32)*((n : ℝ)^2-orderNormSq (fun i => 4*θ i)) +
      (1/128)*((n : ℝ)^2-orderNormSq (fun i => 8*θ i)) +
      (253/32)*orderNormSq (fun i => 2*θ i) + 4*orderNormSq (fun i => 3*θ i) +
      (3/32)*orderNormSq (fun i => 6*θ i) ≤
      32*(n : ℝ)*q-8*(n : ℝ)^2+20*orderNormSq θ := by
  have he := localMinimum_envelope_bound G h q hmiss (fun d => eighthClip (Real.cos d))
    (fun d => eighthClip_ge_kernel (Real.cos d))
    (fun d => eighthClip_ge_neg_two (Real.cos d) (Real.neg_one_le_cos d) (Real.cos_le_one d))
  rw [eighthClip_sum] at he
  linarith

theorem localMinimum_eighthClip_concentration {n : ℕ} (hn : 2 ≤ n)
    (G : Graph n) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/32)
    (hG : (3/4 : ℝ)-η ≤ connectivity G) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ) :
    (37/32)*((n : ℝ)^2-orderNormSq (fun i => 4*θ i)) +
      (1/128)*((n : ℝ)^2-orderNormSq (fun i => 8*θ i)) +
      (573/32)*orderNormSq (fun i => 2*θ i) + 4*orderNormSq (fun i => 3*θ i) +
      (3/32)*orderNormSq (fun i => 6*θ i) ≤
      (112*η+160*η^2)*(n : ℝ)^2 := by
  classical
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : (0 : ℝ) < ((n-1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n-1 by omega)
  have hcast : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have hmin : ((3/4 : ℝ)-η)*((n : ℝ)-1) ≤ (minimumDegree G : ℝ) := by
    have hh := (le_div_iff₀ hden).mp hG
    simpa only [connectivity, hcast] using hh
  let q : ℝ := (1/4+η)*(n : ℝ)
  have hmiss : ∀ i, missingCount G i ≤ q := by
    intro i
    have hm : minimumDegree G ≤ G.degree i := G.minDegree_le_degree i
    have hmR : (minimumDegree G : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast hm
    have he := degree_add_missingCount G i
    dsimp [q]
    nlinarith
  have heigh := localMinimum_eighthClip_missing_bound G h q hmiss
  have htwo := localMinimum_nearQuarter_concentration hn G η hη0 hη1 hG h hns
  dsimp [q] at heigh
  nlinarith

theorem localMinimum_fourth_deficit_approx_101 {n : ℕ} (hn : 2 ≤ n)
    (G : Graph n) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/32)
    (hG : (3/4 : ℝ)-η ≤ connectivity G) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ) :
    (n : ℝ)^2-orderNormSq (fun i => 4*θ i) ≤ (3744/37)*η*(n : ℝ)^2 := by
  have hh := localMinimum_eighthClip_concentration hn G η hη0 hη1 hG h hns
  have hp := mul_nonneg hη0 (sub_nonneg.mpr hη1)
  have he : 112*η+160*η^2 ≤ 117*η := by nlinarith
  have heN := mul_le_mul_of_nonneg_right he (sq_nonneg (n : ℝ))
  have h2 := orderNormSq_nonneg (fun i => 2*θ i)
  have h3 := orderNormSq_nonneg (fun i => 3*θ i)
  have h6 := orderNormSq_nonneg (fun i => 6*θ i)
  have h8 := orderNormSq_le_card_sq (fun i => 8*θ i)
  nlinarith

#print axioms localMinimum_eighthClip_missing_bound
#print axioms localMinimum_eighthClip_concentration
#print axioms localMinimum_fourth_deficit_approx_101
end KuramotoCore
