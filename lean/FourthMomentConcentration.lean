import NearQuarterConcentration
import HessianSufficiency

namespace KuramotoCore

/-- A quadratic upper envelope for a kernel clipped below at -2. -/
noncomputable def quadraticClip (K : ℝ) : ℝ := K + K^2/8

theorem le_quadraticClip (K : ℝ) : K ≤ quadraticClip K := by
  unfold quadraticClip
  nlinarith [sq_nonneg K]

theorem neg_two_le_quadraticClip (K : ℝ) : -2 ≤ quadraticClip K := by
  unfold quadraticClip
  nlinarith [sq_nonneg (K+4)]

/-- Capacity truncation with a polynomial envelope; no trigonometry is assumed. -/
theorem capacity_quadraticClip (P K : ℝ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) :
    P*K ≤ quadraticClip K + 2*(1-P) := by
  have h1 := mul_le_mul_of_nonneg_left (le_quadraticClip K) hP0
  have h2 := mul_nonneg (sub_nonneg.mpr hP1)
    (show 0 ≤ quadraticClip K+2 by linarith [neg_two_le_quadraticClip K])
  nlinarith

noncomputable def basicProjectiveKernel (d : ℝ) : ℝ := 2*Real.cos d*(1-Real.cos d)

theorem quadraticClip_fourier (d : ℝ) :
    quadraticClip (basicProjectiveKernel d) =
      -9/16 + (5/4)*Real.cos d - (1/2)*Real.cos (2*d) -
      (1/4)*Real.cos (3*d) + (1/16)*Real.cos (4*d) := by
  have h4 : Real.cos (4*d) = 8*Real.cos d ^4 - 8*Real.cos d ^2 + 1 := by
    rw [show 4*d = 2*(2*d) by ring, Real.cos_two_mul, Real.cos_two_mul]
    ring
  rw [h4, Real.cos_three_mul, Real.cos_two_mul]
  unfold quadraticClip basicProjectiveKernel
  ring

theorem quadraticClip_sum {n : ℕ} (θ : Phase n) :
    (∑ i : Fin n, ∑ j : Fin n, quadraticClip (basicProjectiveKernel (θ i-θ j))) =
      (-9/16)*(n : ℝ)^2 + (5/4)*orderNormSq θ -
      (1/2)*orderNormSq (fun i => 2*θ i) - (1/4)*orderNormSq (fun i => 3*θ i) +
      (1/16)*orderNormSq (fun i => 4*θ i) := by
  simp_rw [quadraticClip_fourier, mul_sub]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_cos_sub_all θ, sum_cos_sub_all (fun i => 2*θ i),
    sum_cos_sub_all (fun i => 3*θ i), sum_cos_sub_all (fun i => 4*θ i)]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

private theorem ordered_basic_kernel_nonneg {n : ℕ} (G : Graph n)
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

/-- A fourth-moment inequality obtained directly from the physical Hessian
and edge capacities, using only a degree-four trigonometric polynomial. -/
theorem localMinimum_fourth_moment_missing_bound {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (q : ℝ) (hmiss : ∀ i, missingCount G i ≤ q) :
    (n : ℝ)^2 - orderNormSq (fun i => 4*θ i) ≤
      32*(n : ℝ)*q - 8*(n : ℝ)^2 + 20*orderNormSq θ -
      8*orderNormSq (fun i => 2*θ i) - 4*orderNormSq (fun i => 3*θ i) := by
  classical
  have hcap : (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then
      basicProjectiveKernel (θ i-θ j) else 0) ≤
      (∑ i : Fin n, ∑ j : Fin n, quadraticClip (basicProjectiveKernel (θ i-θ j))) +
      2*∑ i : Fin n, missingCount G i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [missingCount_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    by_cases ha : G.Adj i j
    · simpa [ha] using le_quadraticClip (basicProjectiveKernel (θ i-θ j))
    · by_cases he : j = i
      · subst j
        simp [ha, quadraticClip, basicProjectiveKernel]
      · have hh := neg_two_le_quadraticClip (basicProjectiveKernel (θ i-θ j))
        simp only [if_neg ha, if_pos (And.intro he ha), mul_one]
        linarith
  have hmissing : (∑ i : Fin n, missingCount G i) ≤ (n : ℝ)*q := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmiss i)
    simpa using hh
  have hp := ordered_basic_kernel_nonneg G h
  rw [quadraticClip_sum] at hcap
  linarith

theorem localMinimum_fourth_moment_concentration {n : ℕ} (hn : 2 ≤ n)
    (G : Graph n) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/32)
    (hG : (3/4 : ℝ)-η ≤ connectivity G) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ) :
    (n : ℝ)^2-orderNormSq (fun i => 4*θ i) +
      18*orderNormSq (fun i => 2*θ i) + 4*orderNormSq (fun i => 3*θ i) ≤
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
  have hfour := localMinimum_fourth_moment_missing_bound G h q hmiss
  have htwo := localMinimum_nearQuarter_concentration hn G η hη0 hη1 hG h hns
  dsimp [q] at hfour
  nlinarith

theorem localMinimum_fourth_moment_concentration_117 {n : ℕ} (hn : 2 ≤ n)
    (G : Graph n) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/32)
    (hG : (3/4 : ℝ)-η ≤ connectivity G) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ) :
    (n : ℝ)^2-orderNormSq (fun i => 4*θ i) +
      18*orderNormSq (fun i => 2*θ i) + 4*orderNormSq (fun i => 3*θ i) ≤
      117*η*(n : ℝ)^2 := by
  have hh := localMinimum_fourth_moment_concentration hn G η hη0 hη1 hG h hns
  have hp := mul_nonneg hη0 (sub_nonneg.mpr hη1)
  have he : 112*η+160*η^2 ≤ 117*η := by nlinarith
  exact hh.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))

#print axioms localMinimum_fourth_moment_missing_bound
#print axioms localMinimum_fourth_moment_concentration
#print axioms localMinimum_fourth_moment_concentration_117

end KuramotoCore
