import FourthMomentComparison

namespace KuramotoCore

theorem ordered_basic_kernel_nonneg_for_envelopes {n : ℕ} (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then
      basicProjectiveKernel (θ i-θ j) else 0 := by
  classical
  let f := fun i j : Fin n => Real.cos (θ i-θ j)*(1-Real.cos (θ i-θ j))
  have hsymm (i j : Fin n) : f i j = f j i := by
    have hc : Real.cos (θ i-θ j) = Real.cos (θ j-θ i) := by
      rw [← Real.cos_neg (θ i-θ j), neg_sub]
    simp only [f, hc]
  have he : projectiveForm G θ = (1/2 : ℝ)*∑ i : Fin n, ∑ j : Fin n,
      if G.Adj i j then f i j else 0 := by
    unfold projectiveForm
    convert HessianSufficiency.edge_sum_eq_half G f hsymm using 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> rfl
  have hk : (∑ i : Fin n, ∑ j : Fin n,
      if G.Adj i j then basicProjectiveKernel (θ i-θ j) else 0) =
      2*∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then f i j else 0 := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> simp [basicProjectiveKernel, f]
    ring
  have hp := localMinimum_projective_nonneg G h
  rw [hk]
  linarith


/-- Any scalar envelope of the physical projective kernel, bounded below by -2,
produces a graph-level capacity inequality. -/
theorem localMinimum_envelope_bound {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (q : ℝ) (hmiss : ∀ i, missingCount G i ≤ q)
    (p : ℝ → ℝ) (hp : ∀ d, basicProjectiveKernel d ≤ p d)
    (hl : ∀ d, -2 ≤ p d) :
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, p (θ i-θ j)) + 2*(n : ℝ)*q := by
  classical
  have hcap : (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then
      basicProjectiveKernel (θ i-θ j) else 0) ≤
      (∑ i : Fin n, ∑ j : Fin n, p (θ i-θ j)) +
      2*∑ i : Fin n, missingCount G i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [missingCount_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    by_cases ha : G.Adj i j
    · simpa [ha] using hp (θ i-θ j)
    · by_cases he : j = i
      · subst j
        have hh := hp 0
        simpa [ha, basicProjectiveKernel] using hh
      · have hh := hl (θ i-θ j)
        simp only [if_neg ha, if_pos (And.intro he ha), mul_one]
        linarith
  have hmissing : (∑ i : Fin n, missingCount G i) ≤ (n : ℝ)*q := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmiss i)
    simpa using hh
  have hpositive := ordered_basic_kernel_nonneg_for_envelopes G h
  linarith

noncomputable def sixthClip (c : ℝ) : ℝ :=
  2*c*(1-c) + c^2*(1-c)^3*(c+3)/8

theorem sixthClip_ge_kernel (c : ℝ) (hc0 : -1 ≤ c) (hc1 : c ≤ 1) :
    2*c*(1-c) ≤ sixthClip c := by
  have hp := mul_nonneg (mul_nonneg (sq_nonneg c)
    (pow_nonneg (sub_nonneg.mpr hc1) 3)) (show 0 ≤ c+3 by linarith)
  unfold sixthClip
  nlinarith

theorem sixthClip_ge_neg_two (c : ℝ) (hc0 : -1 ≤ c) (hc1 : c ≤ 1) :
    -2 ≤ sixthClip c := by
  have hc2 : c^2 ≤ 1 := by nlinarith
  have hd2 : (1-c)^2 ≤ 4 := by nlinarith
  have hp : c^2*(1-c)^2 ≤ 4 := by
    have hh := mul_le_mul hc2 hd2 (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    norm_num at hh
    exact hh
  have hbase : 0 ≤ (c-2)^2/2-c^2*(1-c)^2/8 := by
    nlinarith [sq_nonneg (c-1)]
  have he : sixthClip c + 2 = (c+1)^2*((c-2)^2/2-c^2*(1-c)^2/8) := by
    unfold sixthClip
    ring
  have hz := mul_nonneg (sq_nonneg (c+1)) hbase
  rw [← he] at hz
  linarith

theorem sixthClip_le_quadraticClip (c : ℝ) :
    sixthClip c ≤ quadraticClip (2*c*(1-c)) := by
  have he : quadraticClip (2*c*(1-c))-sixthClip c = (c*(1-c^2))^2/8 := by
    unfold quadraticClip sixthClip
    ring
  have hp := sq_nonneg (c*(1-c^2))
  linarith

theorem sixthClip_fourier (d : ℝ) :
    sixthClip (Real.cos d) = -73/128 + (5/4)*Real.cos d -
      (127/256)*Real.cos (2*d) - (1/4)*Real.cos (3*d) +
      (9/128)*Real.cos (4*d) - (1/256)*Real.cos (6*d) := by
  have h4 : Real.cos (4*d) = 8*Real.cos d ^4 - 8*Real.cos d ^2 + 1 := by
    rw [show 4*d = 2*(2*d) by ring, Real.cos_two_mul, Real.cos_two_mul]
    ring
  have h6 : Real.cos (6*d) = 32*Real.cos d ^6-48*Real.cos d ^4+
      18*Real.cos d ^2-1 := by
    rw [show 6*d = 3*(2*d) by ring, Real.cos_three_mul, Real.cos_two_mul]
    ring
  rw [h4, h6, Real.cos_three_mul, Real.cos_two_mul]
  unfold sixthClip
  ring

theorem sixthClip_sum {n : ℕ} (θ : Phase n) :
    (∑ i : Fin n, ∑ j : Fin n, sixthClip (Real.cos (θ i-θ j))) =
      (-73/128)*(n : ℝ)^2 + (5/4)*orderNormSq θ -
      (127/256)*orderNormSq (fun i => 2*θ i) - (1/4)*orderNormSq (fun i => 3*θ i) +
      (9/128)*orderNormSq (fun i => 4*θ i) - (1/256)*orderNormSq (fun i => 6*θ i) := by
  simp_rw [sixthClip_fourier, mul_sub]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_cos_sub_all θ, sum_cos_sub_all (fun i => 2*θ i),
    sum_cos_sub_all (fun i => 3*θ i), sum_cos_sub_all (fun i => 4*θ i),
    sum_cos_sub_all (fun i => 6*θ i)]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

theorem localMinimum_sixthClip_missing_bound {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (q : ℝ) (hmiss : ∀ i, missingCount G i ≤ q) :
    (9/8)*((n : ℝ)^2-orderNormSq (fun i => 4*θ i)) +
      (127/16)*orderNormSq (fun i => 2*θ i) + 4*orderNormSq (fun i => 3*θ i) +
      (1/16)*orderNormSq (fun i => 6*θ i) ≤
      32*(n : ℝ)*q-8*(n : ℝ)^2+20*orderNormSq θ := by
  have he := localMinimum_envelope_bound G h q hmiss (fun d => sixthClip (Real.cos d))
    (fun d => sixthClip_ge_kernel (Real.cos d) (Real.neg_one_le_cos d) (Real.cos_le_one d))
    (fun d => sixthClip_ge_neg_two (Real.cos d) (Real.neg_one_le_cos d) (Real.cos_le_one d))
  rw [sixthClip_sum] at he
  linarith

theorem localMinimum_sixthClip_concentration {n : ℕ} (hn : 2 ≤ n)
    (G : Graph n) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/32)
    (hG : (3/4 : ℝ)-η ≤ connectivity G) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ) :
    (9/8)*((n : ℝ)^2-orderNormSq (fun i => 4*θ i)) +
      (287/16)*orderNormSq (fun i => 2*θ i) + 4*orderNormSq (fun i => 3*θ i) +
      (1/16)*orderNormSq (fun i => 6*θ i) ≤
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
  have hsix := localMinimum_sixthClip_missing_bound G h q hmiss
  have htwo := localMinimum_nearQuarter_concentration hn G η hη0 hη1 hG h hns
  dsimp [q] at hsix
  nlinarith

theorem localMinimum_fourth_deficit_104 {n : ℕ} (hn : 2 ≤ n)
    (G : Graph n) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/32)
    (hG : (3/4 : ℝ)-η ≤ connectivity G) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ) :
    (n : ℝ)^2-orderNormSq (fun i => 4*θ i) ≤ 104*η*(n : ℝ)^2 := by
  have hh := localMinimum_sixthClip_concentration hn G η hη0 hη1 hG h hns
  have hp := mul_nonneg hη0 (sub_nonneg.mpr hη1)
  have he : 112*η+160*η^2 ≤ 117*η := by nlinarith
  have heN := mul_le_mul_of_nonneg_right he (sq_nonneg (n : ℝ))
  have h2 := orderNormSq_nonneg (fun i => 2*θ i)
  have h3 := orderNormSq_nonneg (fun i => 3*θ i)
  have h6 := orderNormSq_nonneg (fun i => 6*θ i)
  nlinarith

#print axioms localMinimum_envelope_bound
#print axioms localMinimum_sixthClip_missing_bound
#print axioms localMinimum_sixthClip_concentration
#print axioms localMinimum_fourth_deficit_104
end KuramotoCore
