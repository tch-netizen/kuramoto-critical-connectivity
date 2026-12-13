import QuarterRepairedKernel

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

theorem soft_linear_shift_bound {n : ℕ} (W : Fin n → Fin n → ℝ)
    (j : Fin n → Fin 4) (u : Phase n) (s g : Fin 4 → ℝ) (D : ℝ)
    (_hD : 0≤D) (hW0 : ∀ a b,0≤W a b) (hW1 : ∀ a b,W a b≤1)
    (hs : ∀ a b,|QuarterSupport.pairSin a b*(s a-s b)|≤1)
    (hg : ∀ a b,|g a-g b|≤D) (a : Fin n) :
    |softLinearRow W j u s a-softLinearRow W j (fun b => u b-g (j b)) s a|≤(n : ℝ)*D := by
  have he : softLinearRow W j u s a-softLinearRow W j (fun b => u b-g (j b)) s a=
      -(∑ b,W a b*(QuarterSupport.pairSin (j a) (j b)*(s (j a)-s (j b)))*(g (j a)-g (j b))) := by
    unfold softLinearRow
    have hp : (∑ b,W a b*QuarterSupport.pairSin (j a) (j b)*(u a-u b)*(s (j a)-s (j b)))-
      (∑ b,W a b*QuarterSupport.pairSin (j a) (j b)*((u a-g (j a))-(u b-g (j b)))*(s (j a)-s (j b)))=
        ∑ b,W a b*(QuarterSupport.pairSin (j a) (j b)*(s (j a)-s (j b)))*(g (j a)-g (j b)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro b _hb
      ring
    linarith only [hp]
  rw [he,abs_neg]
  calc
    _≤∑ b,|W a b*(QuarterSupport.pairSin (j a) (j b)*(s (j a)-s (j b)))*(g (j a)-g (j b))| :=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑ _b : Fin n,D := by
      apply Finset.sum_le_sum
      intro b _hb
      rw [abs_mul,abs_mul,abs_of_nonneg (hW0 a b)]
      have hc : W a b*|QuarterSupport.pairSin (j a) (j b)*(s (j a)-s (j b))|≤1 :=
        (mul_le_mul_of_nonneg_left (hs (j a) (j b)) (hW0 a b)).trans (by simpa using hW1 a b)
      exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (by simpa using hg (j a) (j b))
    _=_ := by simp

theorem weighted_shift_scale_bound {n : ℕ} (hn : 0<n) (u : Phase n) (ε F : ℝ)
    (hε : 0≤ε) (hF : (n : ℝ)^2/1024≤F) :
    (n : ℝ)*(960160*ε*(n : ℝ)*(∑ a,|u a|)/F)≤1000000000*ε*(∑ a,|u a|) := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hFp : 0<F := lt_of_lt_of_le (by positivity : (0 : ℝ)<(n : ℝ)^2/1024) hF
  have hU : 0≤∑ a,|u a| := Finset.sum_nonneg (fun a _ => abs_nonneg _)
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hFp).mpr
  have hh := mul_le_mul_of_nonneg_right hF (show 0≤1000000000*ε*(∑ a,|u a|) by positivity)
  have hn0 := mul_nonneg (sq_nonneg (n : ℝ)) (mul_nonneg hε hU)
  nlinarith only [hh,hn0]

theorem weighted_centering_row_energy {n : ℕ} (hn : 0<n) (B : Finset (Fin n))
    (W : Fin n → Fin n → ℝ) (j : Fin n → Fin 4) (u : Phase n) (s M : Fin 4 → ℝ)
    (ε F : ℝ) (hε : 0≤ε) (hF : (n : ℝ)^2/1024≤F)
    (hW0 : ∀ a b,0≤W a b) (hW1 : ∀ a b,W a b≤1)
    (hs : ∀ a b,|QuarterSupport.pairSin a b*(s a-s b)|≤1)
    (hM : ∀ l k,|M l-M k|≤960160*ε*(n : ℝ)*(∑ a,|u a|)) :
    variance B (fun a => softLinearRow W j u s a-
      softLinearRow W j (fun b => u b-M (j b)/F) s a)≤
      1000000000000000000*ε^2*(n : ℝ)^2*variance Finset.univ u := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hFp : 0<F := lt_of_lt_of_le (by positivity : (0 : ℝ)<(n : ℝ)^2/1024) hF
  let U := ∑ a,|u a|
  let D := 960160*ε*(n : ℝ)*U/F
  have hU : 0≤U := Finset.sum_nonneg (fun a _ => abs_nonneg _)
  have hD : 0≤D := by dsimp [D]; positivity
  have hg (l k : Fin 4) : |M l/F-M k/F|≤D := by
    rw [← sub_div,abs_div,abs_of_pos hFp]
    exact div_le_div_of_nonneg_right (hM l k) hFp.le
  have hscale := weighted_shift_scale_bound hn u ε F hε hF
  have hp (a : Fin n) :
      (softLinearRow W j u s a-softLinearRow W j (fun b => u b-M (j b)/F) s a)^2≤
        (1000000000*ε*U)^2 := by
    have hh := (soft_linear_shift_bound W j u s (fun l => M l/F) D hD hW0 hW1 hs hg a).trans hscale
    have he := (sq_le_sq₀ (abs_nonneg _) (show 0≤1000000000*ε*U by positivity)).mpr hh
    simpa only [sq_abs] using he
  have hsums := Finset.sum_le_sum (fun a (_ : a∈B) => hp a)
  simp only [Finset.sum_const,nsmul_eq_mul] at hsums
  have hcard : (B.card : ℝ)≤n := by exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
  have hm := mul_le_mul_of_nonneg_right hcard (sq_nonneg (1000000000*ε*U))
  have hUsq : U^2≤(n : ℝ)*variance Finset.univ u := abs_sum_sq_le_variance Finset.univ u
  have hVm := mul_le_mul_of_nonneg_left hUsq (show 0≤1000000000000000000*ε^2*(n : ℝ) by positivity)
  change variance B _≤_ at hsums
  nlinarith only [hsums,hm,hVm]

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.weighted_centering_row_energy
