import FourthMomentEight

namespace KuramotoCore

/-- Rational envelope suggested by a sampled LP, certified here exactly. -/
noncomputable def contactClip (c : ℝ) : ℝ :=
  2*c*(1-c)+c^2*(1-c)*(2*c-1)^2*(5*c+11)/54

theorem contactClip_ge_kernel (c : ℝ) (hc0 : -1 ≤ c) (hc1 : c ≤ 1) :
    2*c*(1-c) ≤ contactClip c := by
  have hp := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg c)
    (sub_nonneg.mpr hc1)) (sq_nonneg (2*c-1))) (show 0 ≤ 5*c+11 by linarith)
  unfold contactClip
  nlinarith

theorem contactClip_ge_neg_two (c : ℝ) (hc0 : -1 ≤ c) (hc1 : c ≤ 1) :
    -2 ≤ contactClip c := by
  have hc2 : c^2 ≤ 1 := by nlinarith
  have hpoly : 0 ≤ 108-108*c+c^2*(11+36*c-20*c^2) := by
    by_cases hc : 0 ≤ c
    · have hcc : c^2 ≤ c := by nlinarith [mul_nonneg hc (sub_nonneg.mpr hc1)]
      have hb : 0 ≤ 11+36*c-20*c^2 := by nlinarith
      have hp := mul_nonneg (sq_nonneg c) hb
      nlinarith
    · have hcn : c ≤ 0 := le_of_not_ge hc
      have hb : -45 ≤ 11+36*c-20*c^2 := by nlinarith
      have hp := mul_le_mul_of_nonneg_left hb (sq_nonneg c)
      nlinarith
  have he : contactClip c+2 =
      (c+1)^2*(108-108*c+c^2*(11+36*c-20*c^2))/54 := by
    unfold contactClip
    ring
  have hp := mul_nonneg (sq_nonneg (c+1)) hpoly
  linarith

theorem contactClip_fourier (d : ℝ) :
    contactClip (Real.cos d) = -83/144 + (34/27)*Real.cos d -
      (211/432)*Real.cos (2*d) - (55/216)*Real.cos (3*d) +
      (11/144)*Real.cos (4*d) - (1/216)*Real.cos (5*d) -
      (5/432)*Real.cos (6*d) := by
  have h4 : Real.cos (4*d) = 8*Real.cos d ^4 - 8*Real.cos d ^2 + 1 := by
    rw [show 4*d = 2*(2*d) by ring, Real.cos_two_mul, Real.cos_two_mul]
    ring
  have h5 : Real.cos (5*d) = 16*Real.cos d ^5-20*Real.cos d ^3+5*Real.cos d := by
    have hh := Real.two_mul_cos_mul_cos (4*d) d
    rw [show 4*d-d = 3*d by ring, show 4*d+d = 5*d by ring,
      h4, Real.cos_three_mul] at hh
    nlinarith
  have h6 : Real.cos (6*d) = 32*Real.cos d ^6-48*Real.cos d ^4+
      18*Real.cos d ^2-1 := by
    rw [show 6*d = 3*(2*d) by ring, Real.cos_three_mul, Real.cos_two_mul]
    ring
  rw [h6, h5, h4, Real.cos_three_mul, Real.cos_two_mul]
  unfold contactClip
  ring

theorem contactClip_sum {n : ℕ} (θ : Phase n) :
    (∑ i : Fin n, ∑ j : Fin n, contactClip (Real.cos (θ i-θ j))) =
      (-83/144)*(n : ℝ)^2 + (34/27)*orderNormSq θ -
      (211/432)*orderNormSq (fun i => 2*θ i) - (55/216)*orderNormSq (fun i => 3*θ i) +
      (11/144)*orderNormSq (fun i => 4*θ i) - (1/216)*orderNormSq (fun i => 5*θ i) -
      (5/432)*orderNormSq (fun i => 6*θ i) := by
  simp_rw [contactClip_fourier, mul_sub]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_cos_sub_all θ, sum_cos_sub_all (fun i => 2*θ i),
    sum_cos_sub_all (fun i => 3*θ i), sum_cos_sub_all (fun i => 4*θ i),
    sum_cos_sub_all (fun i => 5*θ i), sum_cos_sub_all (fun i => 6*θ i)]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

theorem localMinimum_contactClip_missing_bound {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (q : ℝ) (hmiss : ∀ i, missingCount G i ≤ q) :
    33*((n : ℝ)^2-orderNormSq (fun i => 4*θ i)) +
      211*orderNormSq (fun i => 2*θ i) + 110*orderNormSq (fun i => 3*θ i) +
      2*orderNormSq (fun i => 5*θ i) + 5*orderNormSq (fun i => 6*θ i) ≤
      864*(n : ℝ)*q-216*(n : ℝ)^2+544*orderNormSq θ := by
  have he := localMinimum_envelope_bound G h q hmiss (fun d => contactClip (Real.cos d))
    (fun d => contactClip_ge_kernel (Real.cos d) (Real.neg_one_le_cos d) (Real.cos_le_one d))
    (fun d => contactClip_ge_neg_two (Real.cos d) (Real.neg_one_le_cos d) (Real.cos_le_one d))
  rw [contactClip_sum] at he
  linarith

theorem localMinimum_contactClip_concentration {n : ℕ} (hn : 2 ≤ n)
    (G : Graph n) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/32)
    (hG : (3/4 : ℝ)-η ≤ connectivity G) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ) :
    33*((n : ℝ)^2-orderNormSq (fun i => 4*θ i)) +
      483*orderNormSq (fun i => 2*θ i) + 110*orderNormSq (fun i => 3*θ i) +
      2*orderNormSq (fun i => 5*θ i) + 5*orderNormSq (fun i => 6*θ i) ≤
      (3040*η+4352*η^2)*(n : ℝ)^2 := by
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
  have hclip := localMinimum_contactClip_missing_bound G h q hmiss
  have htwo := localMinimum_nearQuarter_concentration hn G η hη0 hη1 hG h hns
  dsimp [q] at hclip
  nlinarith

theorem localMinimum_fourth_deficit_3176_div_33 {n : ℕ} (hn : 2 ≤ n)
    (G : Graph n) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/32)
    (hG : (3/4 : ℝ)-η ≤ connectivity G) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ) :
    (n : ℝ)^2-orderNormSq (fun i => 4*θ i) ≤ (3176/33)*η*(n : ℝ)^2 := by
  have hh := localMinimum_contactClip_concentration hn G η hη0 hη1 hG h hns
  have hp := mul_nonneg hη0 (sub_nonneg.mpr hη1)
  have he : 3040*η+4352*η^2 ≤ 3176*η := by nlinarith
  have heN := mul_le_mul_of_nonneg_right he (sq_nonneg (n : ℝ))
  have h2 := orderNormSq_nonneg (fun i => 2*θ i)
  have h3 := orderNormSq_nonneg (fun i => 3*θ i)
  have h5 := orderNormSq_nonneg (fun i => 5*θ i)
  have h6 := orderNormSq_nonneg (fun i => 6*θ i)
  nlinarith

#print axioms localMinimum_contactClip_missing_bound
#print axioms localMinimum_contactClip_concentration
#print axioms localMinimum_fourth_deficit_3176_div_33
end KuramotoCore
