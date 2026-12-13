import TypedMomentCovariance

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

theorem repairedKernel_unit_bounds {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (ε : ℝ) (hε : 0≤ε)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (hV : ∀ l a b,0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
      (1-48000*ε)*edge G a.val b.val≤V l a b) (a b : Fin n) :
    0≤repairedKernel G B j V a b ∧ repairedKernel G B j V a b≤1 := by
  classical
  by_cases ha : a∈B
  · by_cases hb : b∈B
    · have hh := repairedKernel_bounds G B j ε hε V hV a b ha hb
      exact ⟨hh.1,hh.2.1.trans (edge_le_one G a b)⟩
    · rw [repairedKernel_outside G B j V a b hb]
      norm_num
  · rw [repairedKernel_symm G B j V a b,repairedKernel_outside G B j V b a ha]
    norm_num

/-- The actual physical rows are quantitatively close to the exactly
weighted-centered repaired parent, with no regularity assumption on its degrees. -/
theorem physical_centered_row_energy {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/100000000000000000000) (hu : ∀ a,|u a|≤ε)
    (s : Fin 4 → ℝ)
    (hs : ∀ a b d,|d|≤2*ε→
      |(QuarterSupport.pairCos a b*Real.cos d-QuarterSupport.pairSin a b*Real.sin d+
        QuarterSupport.pairSin a b*d)*(s a-s b)|≤
        (if b=a+2 then (2 : ℝ) else 0)+2*ε*|d|)
    (hcoef : ∀ a b,|QuarterSupport.pairSin a b*(s a-s b)|≤1)
    (V : (l : Fin 4) → retainedQuarterVertices (oppositeGoodSet G j ε) j l →
      retainedQuarterVertices (oppositeGoodSet G j ε) j (l+1) → ℝ)
    (hV : ∀ l a b,0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
      (1-48000*ε)*edge G a.val b.val≤V l a b)
    (M : Fin 4 → ℝ) (F : ℝ) (hF : (n : ℝ)^2/1024≤F)
    (hM : ∀ l k,|M l-M k|≤960160*ε*(n : ℝ)*(∑ a,|u a|)) :
    variance (oppositeGoodSet G j ε) (fun a => softPhysicalRow G θ j s a-
      softLinearRow (repairedKernel G (oppositeGoodSet G j ε) j V) j
        (fun b => u b-M (j b)/F) s a)≤400*ε*(n : ℝ)^2*variance Finset.univ u := by
  let B := oppositeGoodSet G j ε
  let W := repairedKernel G B j V
  have hunit := repairedKernel_unit_bounds G B j ε hε.le V hV
  have hr := physical_repaired_row_energy hn G h α j m u hθ ε hε
    (by linarith only [hsmall]) hu s hs hcoef W
    (fun a ha b hb => (repairedKernel_bounds G B j ε hε.le V hV a b ha hb).2.1)
    (fun a ha b hb => (repairedKernel_bounds G B j ε hε.le V hV a b ha hb).2.2)
    (fun a _ha b hb => repairedKernel_outside G B j V a b hb)
  have hc := weighted_centering_row_energy hn B W j u s M ε F hε.le hF
    (fun a b => (hunit a b).1) (fun a b => (hunit a b).2) hcoef hM
  have ht := variance_difference_triangle B (softPhysicalRow G θ j s)
    (softLinearRow W j u s) (softLinearRow W j (fun b => u b-M (j b)/F) s)
  have hscalar : 1000000000000000000*ε≤40 := by linarith only [hsmall]
  have hm := mul_le_mul_of_nonneg_right hscalar
    (show 0≤ε*(n : ℝ)^2*variance Finset.univ u from
      mul_nonneg (mul_nonneg hε.le (sq_nonneg _)) (Finset.sum_nonneg (fun a _ => sq_nonneg _)))
  nlinarith only [hr,hc,ht,hm]

theorem physical_centered_coupling_error {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/100000000000000000000) (hu : ∀ a,|u a|≤ε)
    (s : Fin 4 → ℝ)
    (hs : ∀ a b d,|d|≤2*ε→
      |(QuarterSupport.pairCos a b*Real.cos d-QuarterSupport.pairSin a b*Real.sin d+
        QuarterSupport.pairSin a b*d)*(s a-s b)|≤
        (if b=a+2 then (2 : ℝ) else 0)+2*ε*|d|)
    (hcoef : ∀ a b,|QuarterSupport.pairSin a b*(s a-s b)|≤1)
    (V : (l : Fin 4) → retainedQuarterVertices (oppositeGoodSet G j ε) j l →
      retainedQuarterVertices (oppositeGoodSet G j ε) j (l+1) → ℝ)
    (hV : ∀ l a b,0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
      (1-48000*ε)*edge G a.val b.val≤V l a b)
    (M : Fin 4 → ℝ) (F : ℝ) (hF : (n : ℝ)^2/1024≤F)
    (hM : ∀ l k,|M l-M k|≤960160*ε*(n : ℝ)*(∑ a,|u a|))
    (v : Phase n) (hv : ∀ a,a∉oppositeGoodSet G j ε→v a=0) :
    (physicalCoupling G θ (fun a => s (j a)) v-
      ∑ a∈oppositeGoodSet G j ε,v a*softLinearRow (repairedKernel G (oppositeGoodSet G j ε) j V) j
        (fun b => u b-M (j b)/F) s a)^2≤
      400*ε*(n : ℝ)^2*variance Finset.univ u*variance Finset.univ v := by
  let B := oppositeGoodSet G j ε
  let R := fun a => softPhysicalRow G θ j s a-
    softLinearRow (repairedKernel G B j V) j (fun b => u b-M (j b)/F) s a
  have he : physicalCoupling G θ (fun a => s (j a)) v-
      (∑ a∈B,v a*softLinearRow (repairedKernel G B j V) j (fun b => u b-M (j b)/F) s a)=
        ∑ a∈B,R a*v a := by
    rw [physical_coupling_eq_retained_rows G θ B j s v hv,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _ha
    dsimp [R]
    ring
  rw [he]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq B R v
  have hr := physical_centered_row_energy hn G h α j m u hθ ε hε hsmall hu s hs hcoef V hV M F hF hM
  have hm := mul_le_mul_of_nonneg_right hr
    (show 0≤variance B v from Finset.sum_nonneg (fun a _ => sq_nonneg _))
  change _≤variance B R*variance B v at hc
  have hh := hc.trans hm
  rw [supported_variance_eq B v hv] at hh
  exact hh

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.physical_centered_coupling_error
