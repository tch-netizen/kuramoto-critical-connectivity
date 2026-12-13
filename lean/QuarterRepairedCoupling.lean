import QuarterLinearRepair

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

theorem variance_difference_triangle {n : ℕ} (B : Finset (Fin n)) (f g k : Phase n) :
    variance B (fun a => f a-k a)≤
      2*variance B (fun a => f a-g a)+2*variance B (fun a => g a-k a) := by
  unfold variance
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _ha
  dsimp only
  nlinarith only [sq_nonneg (f a-2*g a+k a)]

theorem physical_repaired_row_energy {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/1000000000) (hu : ∀ a,|u a|≤ε)
    (s : Fin 4 → ℝ)
    (hs : ∀ a b d,|d|≤2*ε→
      |(QuarterSupport.pairCos a b*Real.cos d-QuarterSupport.pairSin a b*Real.sin d+
        QuarterSupport.pairSin a b*d)*(s a-s b)|≤
        (if b=a+2 then (2 : ℝ) else 0)+2*ε*|d|)
    (hcoef : ∀ a b,|QuarterSupport.pairSin a b*(s a-s b)|≤1)
    (W : Fin n → Fin n → ℝ)
    (hW : ∀ a∈oppositeGoodSet G j ε,∀ b∈oppositeGoodSet G j ε,W a b≤edge G a b)
    (hretain : ∀ a∈oppositeGoodSet G j ε,∀ b∈oppositeGoodSet G j ε,
      (1-48000*ε)*edge G a b≤W a b)
    (houtside : ∀ a∈oppositeGoodSet G j ε,∀ b,b∉oppositeGoodSet G j ε→W a b=0) :
    variance (oppositeGoodSet G j ε)
      (fun a => softPhysicalRow G θ j s a-softLinearRow W j u s a)≤
      160*ε*(n : ℝ)^2*variance Finset.univ u := by
  let B := oppositeGoodSet G j ε
  have ht := physical_soft_taylor_energy G h α j m u hθ ε hε.le
    (by linarith only [hsmall]) hu s hs
  have hb := localMinimum_goodSet_card hn G h α j m u hθ ε hε
    (by linarith only [hsmall]) hu
  have he := (localMinimum_goodSet_energy hn G h α j m u hθ ε hε.le
    (by linarith only [hsmall]) hu).1
  have hr := soft_linear_repair_energy G B j u s hcoef W ε 48000 hε.le (by norm_num)
    hW hretain houtside hb he
  have htri := variance_difference_triangle B (softPhysicalRow G θ j s)
    (softLinearRow (edge G) j u s) (softLinearRow W j u s)
  have hscalar : (8*(48000 : ℝ)^2+72)*ε≤24 := by nlinarith only [hsmall]
  have hm := mul_le_mul_of_nonneg_right hscalar
    (show 0≤ε*(n : ℝ)^2*variance Finset.univ u from
      mul_nonneg (mul_nonneg hε.le (sq_nonneg _)) (Finset.sum_nonneg (fun a _ => sq_nonneg _)))
  nlinarith only [ht,hr,htri,hm]

/-- Quantitative transfer from actual Hessian coupling to an explicitly
retained, relatively repaired kernel. Symmetry and balance are not silently
assumed here; they are separate requirements of the parent moment model. -/
theorem physical_repaired_coupling_error {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/1000000000) (hu : ∀ a,|u a|≤ε)
    (s : Fin 4 → ℝ)
    (hs : ∀ a b d,|d|≤2*ε→
      |(QuarterSupport.pairCos a b*Real.cos d-QuarterSupport.pairSin a b*Real.sin d+
        QuarterSupport.pairSin a b*d)*(s a-s b)|≤
        (if b=a+2 then (2 : ℝ) else 0)+2*ε*|d|)
    (hcoef : ∀ a b,|QuarterSupport.pairSin a b*(s a-s b)|≤1)
    (W : Fin n → Fin n → ℝ)
    (hW : ∀ a∈oppositeGoodSet G j ε,∀ b∈oppositeGoodSet G j ε,W a b≤edge G a b)
    (hretain : ∀ a∈oppositeGoodSet G j ε,∀ b∈oppositeGoodSet G j ε,
      (1-48000*ε)*edge G a b≤W a b)
    (houtside : ∀ a∈oppositeGoodSet G j ε,∀ b,b∉oppositeGoodSet G j ε→W a b=0)
    (v : Phase n) (hv : ∀ a,a∉oppositeGoodSet G j ε→v a=0) :
    (physicalCoupling G θ (fun a => s (j a)) v-
      ∑ a∈oppositeGoodSet G j ε,v a*softLinearRow W j u s a)^2≤
      160*ε*(n : ℝ)^2*variance Finset.univ u*variance Finset.univ v := by
  let B := oppositeGoodSet G j ε
  let R := fun a => softPhysicalRow G θ j s a-softLinearRow W j u s a
  have he : physicalCoupling G θ (fun a => s (j a)) v-
      (∑ a∈B,v a*softLinearRow W j u s a)=∑ a∈B,R a*v a := by
    rw [physical_coupling_eq_retained_rows G θ B j s v hv,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _ha
    dsimp [R]
    ring
  rw [he]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq B R v
  have hr := physical_repaired_row_energy hn G h α j m u hθ ε hε hsmall hu s hs hcoef W hW hretain houtside
  have hm := mul_le_mul_of_nonneg_right hr
    (show 0≤variance B v from Finset.sum_nonneg (fun a _ => sq_nonneg _))
  change _≤variance B R*variance B v at hc
  have hh := hc.trans hm
  rw [supported_variance_eq B v hv] at hh
  exact hh

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.physical_repaired_coupling_error
