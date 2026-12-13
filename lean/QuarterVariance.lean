import QuarterCenter
import QuarterVarianceScalar

namespace KuramotoCore.QuarterCenter

theorem V_nonneg {n : ℕ} (θ : Phase n) (φ : ℝ) : 0 ≤ V θ φ := by
  unfold V
  exact Finset.sum_nonneg (fun i _ =>
    scalar_quarter_variance_nonneg _ (c_pos θ φ i) (c_le_one θ φ i))

theorem quarter_defect_sum_lower {n : ℕ} (θ : Phase n) (φ : ℝ) :
    (4+2*Real.sqrt 2)*((n : ℝ)-Y θ φ) ≤
      (n : ℝ)-∑ i : Fin n, Real.cos (4*(θ i-φ)) := by
  have he : (4+2*Real.sqrt 2)*((n : ℝ)-Y θ φ) =
      ∑ i : Fin n, (4+2*Real.sqrt 2)*(1-c θ φ i) := by
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Y]
    ring
  rw [he]
  calc
    _ ≤ ∑ i : Fin n, (1-Real.cos (4*(θ i-φ))) := by
      apply Finset.sum_le_sum
      intro i hi
      have hh := scalar_quarter_defect_lower (c θ φ i) (c_pos θ φ i)
        (inv_sqrt_two_le_c θ φ i) (c_le_one θ φ i)
      rw [fourth_row_identity]
      nlinarith
    _ = _ := by simp [Finset.sum_sub_distrib]

theorem variance_sum_upper {n : ℕ} (θ : Phase n) (φ : ℝ) :
    V θ φ ≤ (1+Real.sqrt 2)*((n : ℝ)-Y θ φ) := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    scalar_quarter_variance_upper (c θ φ i) (c_pos θ φ i)
      (inv_sqrt_two_le_c θ φ i) (c_le_one θ φ i))
  change V θ φ ≤ _ at hh
  convert hh using 1
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Y]
  ring

/-- Centering by maximizing the nearest-quarter cosine sum controls the true
quarter variance by the fourth Fourier moment. -/
theorem maximizing_variance_bound {n : ℕ} (θ : Phase n) (φ : ℝ)
    (hmax : ∀ ψ, Y θ ψ ≤ Y θ φ) :
    2*Real.sqrt 2*V θ φ ≤
      (n : ℝ)-Real.sqrt (orderNormSq (fun i => 4*θ i)) := by
  obtain ⟨ψ,hψ⟩ := exists_fourth_aligned θ
  have hD := quarter_defect_sum_lower θ ψ
  rw [hψ] at hD
  have hV := variance_sum_upper θ φ
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hid : (2*Real.sqrt 2)*(1+Real.sqrt 2) = 4+2*Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2*Real.sqrt 2*V θ φ ≤ (2*Real.sqrt 2)*((1+Real.sqrt 2)*((n : ℝ)-Y θ φ)) :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    _ = (4+2*Real.sqrt 2)*((n : ℝ)-Y θ φ) := by rw [← mul_assoc, hid]
    _ ≤ (4+2*Real.sqrt 2)*((n : ℝ)-Y θ ψ) :=
      mul_le_mul_of_nonneg_left (by linarith [hmax ψ]) (by positivity)
    _ ≤ _ := hD

theorem maximizing_variance_deficit {n : ℕ} (θ : Phase n) (φ : ℝ)
    (hmax : ∀ ψ, Y θ ψ ≤ Y θ φ) :
    4*Real.sqrt 2*(n : ℝ)*V θ φ-8*(V θ φ)^2 ≤
      (n : ℝ)^2-orderNormSq (fun i => 4*θ i) := by
  have hb := maximizing_variance_bound θ φ hmax
  have hsM : (Real.sqrt (orderNormSq (fun i => 4*θ i)))^2 =
      orderNormSq (fun i => 4*θ i) := Real.sq_sqrt (orderNormSq_nonneg _)
  have hs := Real.sqrt_nonneg (orderNormSq (fun i => 4*θ i))
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hsV : (Real.sqrt 2)^2*(V θ φ)^2 = 2*(V θ φ)^2 := by rw [hs2]
  have hl : 0 ≤ (n : ℝ)-2*Real.sqrt 2*V θ φ-Real.sqrt (orderNormSq (fun i => 4*θ i)) := by
    linarith
  have hr : 0 ≤ (n : ℝ)-2*Real.sqrt 2*V θ φ+Real.sqrt (orderNormSq (fun i => 4*θ i)) := by
    linarith
  have hp := mul_nonneg hl hr
  nlinarith

/-- A new C94-type necessary condition stated for actual graph local minima
and an actual maximizing quarter center. -/
theorem localMinimum_centered_moment_bound {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (q : ℝ) (hmiss : ∀ i, missingCount G i ≤ q)
    (φ : ℝ) (hmax : ∀ ψ, Y θ ψ ≤ Y θ φ) :
    110546714289*(4*Real.sqrt 2*(n : ℝ)*V θ φ-8*(V θ φ)^2) ≤
      2700000000000*(n : ℝ)*q-675000000000*(n : ℝ)^2+
      1704104146574*orderNormSq θ-661361132654*orderNormSq (fun i => 2*θ i) := by
  have hv := maximizing_variance_deficit θ φ hmax
  have hc := localMinimum_certifiedClip_missing_bound G h q hmiss
  linarith

theorem localMinimum_centered_variance_thirty_two {n : ℕ} (hn : 2 ≤ n)
    (G : Graph n) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/32)
    (hG : (3/4 : ℝ)-η ≤ connectivity G) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ)
    (φ : ℝ) (hmax : ∀ ψ, Y θ ψ ≤ Y θ φ) :
    V θ φ ≤ 32*η*(n : ℝ) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hV := V_nonneg θ φ
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hfirst := maximizing_variance_bound θ φ hmax
  have hroot := Real.sqrt_nonneg (orderNormSq (fun i => 4*θ i))
  have hsmall : 2*Real.sqrt 2*V θ φ ≤ (n : ℝ) := by linarith
  have hm := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 2*Real.sqrt 2*V θ φ by positivity)
  have he : (2*Real.sqrt 2*V θ φ)*(2*Real.sqrt 2*V θ φ) = 8*(V θ φ)^2 := by
    calc
      _ = 4*(Real.sqrt 2)^2*(V θ φ)^2 := by ring
      _ = _ := by rw [hs2]; ring
  rw [he] at hm
  have hD := maximizing_variance_deficit θ φ hmax
  have hbound := localMinimum_fourth_deficit_ninety hn G η hη0 hη1 hG h hns
  have hslo : (45/32 : ℝ) ≤ Real.sqrt 2 := by nlinarith
  have hprod := mul_le_mul_of_nonneg_right hslo (show 0 ≤ (n : ℝ)*V θ φ by positivity)
  have hscaled : (n : ℝ)*V θ φ ≤ (n : ℝ)*(32*η*(n : ℝ)) := by nlinarith
  exact (mul_le_mul_left hN).mp hscaled

#print axioms maximizing_variance_bound
#print axioms maximizing_variance_deficit
#print axioms localMinimum_centered_moment_bound
#print axioms localMinimum_centered_variance_thirty_two
end KuramotoCore.QuarterCenter
