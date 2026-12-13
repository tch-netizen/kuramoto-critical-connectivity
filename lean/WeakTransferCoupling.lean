import WeakTransferEstimates

open scoped BigOperators
namespace KuramotoCore.QuarterRepair
open Round12.TinyTrial QuarterKernel Round12.PhysicalDual Round12.WeakStray

theorem trimmed_centered_row_energy {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/100000000000000000000) (hu : ∀ a,|u a|≤ε)
    (B : Finset (Fin n)) (U : ℝ)
    (hU : 0≤U) (hUsq : U^2≤(n : ℝ)*variance Finset.univ u)
    (hb : ((outside B).card : ℝ)≤3*ε*(n : ℝ))
    (he : variance (outside B) u≤3*ε*variance Finset.univ u)
    (ho : (∑a,fullOppositeRow G j a)≤16*(n : ℝ)*variance Finset.univ u)
    (hrow : ∀a∈B,fullOppositeRow G j a≤ε*(n : ℝ))
    (s : Fin 4 → ℝ)
    (hs : ∀ a b d,|d|≤2*ε→
      |(QuarterSupport.pairCos a b*Real.cos d-QuarterSupport.pairSin a b*Real.sin d+
        QuarterSupport.pairSin a b*d)*(s a-s b)|≤
        (if b=a+2 then (2 : ℝ) else 0)+2*ε*|d|)
    (hcoef : ∀ a b,|QuarterSupport.pairSin a b*(s a-s b)|≤1)
    (V : (l : Fin 4) → retainedQuarterVertices B j l →
      retainedQuarterVertices B j (l+1) → ℝ)
    (hV : ∀ l a b,0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
      (1-48000*ε)*edge G a.val b.val≤V l a b)
    (M : Fin 4 → ℝ) (F : ℝ) (hF : (n : ℝ)^2/1024≤F)
    (hM : ∀ l k,|M l-M k|≤960160*ε*(n : ℝ)*U) :
    variance B (fun a => softPhysicalRow G θ j s a-
      softLinearRow (repairedKernel G B j V) j
        (fun b => u b-M (j b)/F) s a)≤1000*ε*(n : ℝ)^2*variance Finset.univ u := by
  let W := repairedKernel G B j V
  have hunit := repairedKernel_unit_bounds G B j ε hε.le V hV
  have htay := weak_row_error_energy B u (fullOppositeRow G j)
    (fun a => softPhysicalRow G θ j s a-softLinearRow (edge G) j u s a) ε hε.le
    (by linarith only [hsmall]) (fullOppositeRow_nonneg G j) hrow ho
    (fun a _ => soft_row_taylor_bound G θ α j m u hθ ε hε.le hu s hs a)
  have hrep := soft_linear_repair_energy G B j u s hcoef W ε 48000 hε.le (by norm_num)
    (fun a ha b hb' => (repairedKernel_bounds G B j ε hε.le V hV a b ha hb').2.1)
    (fun a ha b hb' => (repairedKernel_bounds G B j ε hε.le V hV a b ha hb').2.2)
    (fun a _ha b hb' => repairedKernel_outside G B j V a b hb') hb he
  have htri := variance_difference_triangle B (softPhysicalRow G θ j s)
    (softLinearRow (edge G) j u s) (softLinearRow W j u s)
  have hc := weak_centering_energy hn B W j u s M U ε F hU hUsq hε.le hF
    (fun a b => (hunit a b).1) (fun a b => (hunit a b).2) hcoef hM
  have ht := variance_difference_triangle B (softPhysicalRow G θ j s)
    (softLinearRow W j u s) (softLinearRow W j (fun b => u b-M (j b)/F) s)
  have hscalar : 1000000000000000000*ε≤40 := by linarith only [hsmall]
  have hm := mul_le_mul_of_nonneg_right hscalar
    (show 0≤ε*(n : ℝ)^2*variance Finset.univ u from
      mul_nonneg (mul_nonneg hε.le (sq_nonneg _)) (Finset.sum_nonneg (fun a _ => sq_nonneg _)))
  have hv0 := mul_nonneg (mul_nonneg hε.le (sq_nonneg (n : ℝ)))
    (show 0≤variance Finset.univ u from Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have h2 := mul_nonneg (sq_nonneg ε) (mul_nonneg (sq_nonneg (n : ℝ))
    (show 0≤variance Finset.univ u from Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  nlinarith only [htay,hrep,htri,hc,ht,hm,hv0,h2]

theorem trimmed_centered_coupling_error {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/100000000000000000000) (hu : ∀ a,|u a|≤ε)
    (B : Finset (Fin n)) (U : ℝ)
    (hU : 0≤U) (hUsq : U^2≤(n : ℝ)*variance Finset.univ u)
    (hb : ((outside B).card : ℝ)≤3*ε*(n : ℝ))
    (he : variance (outside B) u≤3*ε*variance Finset.univ u)
    (ho : (∑a,fullOppositeRow G j a)≤16*(n : ℝ)*variance Finset.univ u)
    (hrow : ∀a∈B,fullOppositeRow G j a≤ε*(n : ℝ))
    (s : Fin 4 → ℝ)
    (hs : ∀ a b d,|d|≤2*ε→
      |(QuarterSupport.pairCos a b*Real.cos d-QuarterSupport.pairSin a b*Real.sin d+
        QuarterSupport.pairSin a b*d)*(s a-s b)|≤
        (if b=a+2 then (2 : ℝ) else 0)+2*ε*|d|)
    (hcoef : ∀ a b,|QuarterSupport.pairSin a b*(s a-s b)|≤1)
    (V : (l : Fin 4) → retainedQuarterVertices B j l →
      retainedQuarterVertices B j (l+1) → ℝ)
    (hV : ∀ l a b,0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
      (1-48000*ε)*edge G a.val b.val≤V l a b)
    (M : Fin 4 → ℝ) (F : ℝ) (hF : (n : ℝ)^2/1024≤F)
    (hM : ∀ l k,|M l-M k|≤960160*ε*(n : ℝ)*U)
    (v : Phase n) (hv : ∀ a,a∉B→v a=0) :
    (physicalCoupling G θ (fun a => s (j a)) v-
      ∑ a∈B,v a*softLinearRow (repairedKernel G B j V) j
        (fun b => u b-M (j b)/F) s a)^2≤
      1000*ε*(n : ℝ)^2*variance Finset.univ u*variance Finset.univ v := by
  let R := fun a => softPhysicalRow G θ j s a-
    softLinearRow (repairedKernel G B j V) j (fun b => u b-M (j b)/F) s a
  have heq : physicalCoupling G θ (fun a => s (j a)) v-
      (∑ a∈B,v a*softLinearRow (repairedKernel G B j V) j (fun b => u b-M (j b)/F) s a)=
        ∑ a∈B,R a*v a := by
    rw [physical_coupling_eq_retained_rows G θ B j s v hv,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _ha
    dsimp [R]
    ring
  rw [heq]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq B R v
  have hr := trimmed_centered_row_energy hn G α j m u hθ ε hε hsmall hu B U hU hUsq hb he ho hrow s hs hcoef V hV M F hF hM
  have hm := mul_le_mul_of_nonneg_right hr
    (show 0≤variance B v from Finset.sum_nonneg (fun a _ => sq_nonneg _))
  change _≤variance B R*variance B v at hc
  have hh := hc.trans hm
  rw [supported_variance_eq B v hv] at hh
  exact hh


end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.trimmed_centered_coupling_error
