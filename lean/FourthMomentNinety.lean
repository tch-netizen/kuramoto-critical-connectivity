import ClippingCertificate

namespace KuramotoCore

theorem certifiedClip_sum {n : ℕ} (θ : Phase n) :
    (∑ i : Fin n, ∑ j : Fin n, certifiedClip (Real.cos (θ i-θ j))) =
      (-261848904763/450000000000 : ℝ)*(n : ℝ)^2 + (852052073287/675000000000 : ℝ)*orderNormSq θ + (-330680566327/675000000000 : ℝ)*orderNormSq (fun i => 2*θ i) + (-346642817323/1350000000000 : ℝ)*orderNormSq (fun i => 3*θ i) + (36848904763/450000000000 : ℝ)*orderNormSq (fun i => 4*θ i) + (-1324117043/270000000000 : ℝ)*orderNormSq (fun i => 5*θ i) + (-2307987763/337500000000 : ℝ)*orderNormSq (fun i => 6*θ i) + (-52679979/20000000000 : ℝ)*orderNormSq (fun i => 10*θ i) + (-7784667/12500000000 : ℝ)*orderNormSq (fun i => 13*θ i) + (-63038349/100000000000 : ℝ)*orderNormSq (fun i => 14*θ i) := by
  simp_rw [certifiedClip_fourier, mul_sub, one_mul]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_cos_sub_all θ, sum_cos_sub_all (fun i => 2*θ i), sum_cos_sub_all (fun i => 3*θ i), sum_cos_sub_all (fun i => 4*θ i), sum_cos_sub_all (fun i => 5*θ i), sum_cos_sub_all (fun i => 6*θ i), sum_cos_sub_all (fun i => 10*θ i), sum_cos_sub_all (fun i => 13*θ i), sum_cos_sub_all (fun i => 14*θ i)]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

theorem localMinimum_certifiedClip_missing_bound {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (q : ℝ) (hmiss : ∀ i, missingCount G i ≤ q) :
    (36848904763/450000000000 : ℝ)*((n : ℝ)^2-orderNormSq (fun i => 4*θ i)) ≤
      2*(n : ℝ)*q-(1/2)*(n : ℝ)^2+(852052073287/675000000000 : ℝ)*orderNormSq θ +
      (-330680566327/675000000000 : ℝ)*orderNormSq (fun i => 2*θ i) := by
  have he := localMinimum_envelope_bound G h q hmiss (fun d => certifiedClip (Real.cos d))
    (fun d => certifiedClip_ge_kernel (Real.cos d) (Real.neg_one_le_cos d) (Real.cos_le_one d))
    (fun d => certifiedClip_ge_neg_two (Real.cos d) (Real.neg_one_le_cos d) (Real.cos_le_one d))
  rw [certifiedClip_sum] at he
  have h3 := orderNormSq_nonneg (fun i => 3*θ i)
  have h5 := orderNormSq_nonneg (fun i => 5*θ i)
  have h6 := orderNormSq_nonneg (fun i => 6*θ i)
  have h10 := orderNormSq_nonneg (fun i => 10*θ i)
  have h13 := orderNormSq_nonneg (fun i => 13*θ i)
  have h14 := orderNormSq_nonneg (fun i => 14*θ i)
  nlinarith

theorem localMinimum_fourth_deficit_ninety {n : ℕ} (hn : 2 ≤ n)
    (G : Graph n) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/32)
    (hG : (3/4 : ℝ)-η ≤ connectivity G) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ) :
    (n : ℝ)^2-orderNormSq (fun i => 4*θ i) ≤ 90*η*(n : ℝ)^2 := by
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
  have hclip := localMinimum_certifiedClip_missing_bound G h q hmiss
  have htwo := localMinimum_nearQuarter_concentration hn G η hη0 hη1 hG h hns
  dsimp [q] at hclip
  have hp := mul_nonneg hη0 (sub_nonneg.mpr hη1)
  have he : 8*η+16*η^2 ≤ (17/2)*η := by nlinarith
  have heN := mul_le_mul_of_nonneg_right he (sq_nonneg (n : ℝ))
  have h2 := orderNormSq_nonneg (fun i => 2*θ i)
  have hηN := mul_nonneg hη0 (sq_nonneg (n : ℝ))
  nlinarith

#print axioms localMinimum_certifiedClip_missing_bound
#print axioms localMinimum_fourth_deficit_ninety
end KuramotoCore
