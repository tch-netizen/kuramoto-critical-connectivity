import WeakMainMask

open scoped BigOperators
namespace KuramotoCore.QuarterRepair
open Round12.TinyTrial QuarterKernel Round12.PhysicalDual Round12.WeakStray

theorem trimmed_hard_budget {n : ℕ} (_hn : 0<n) (G : Graph n) {θ : Phase n}
    (B : Finset (Fin n)) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0<ε) (hb : ((outside B).card : ℝ)≤3*ε*(n : ℝ)) (hu : ∀ a,|u a|≤ε)
    (v : Phase n) (hv : ∀ a,a∉B→v a=0) :
    hessianForm G θ v≤retainedCliqueEnergy B j v+
      8*ε*(n : ℝ)*variance Finset.univ v := by
  classical
  have hp (a b : Fin n) :
      edge G a b*Real.cos (θ a-θ b)*(v a-v b)^2≤
        (if j a=j b then (v a-v b)^2 else 0)+2*ε*(v a-v b)^2 := by
    have hc := (pair_trig_of_lifts θ α j m u hθ a b).1
    have hq := quarter_cosine_upper (j a) (j b) (u a-u b) ε hε.le
      ((abs_sub (u a) (u b)).trans (by linarith only [hu a,hu b]))
    rw [← hc] at hq
    have hm := mul_le_mul_of_nonneg_left hq (edge_nonneg G a b)
    have he := mul_le_mul_of_nonneg_right (edge_le_one G a b)
      (show 0≤(if j a=j b then (1 : ℝ) else 0)+2*ε by split_ifs <;> positivity)
    have hh := mul_le_mul_of_nonneg_right (hm.trans he) (sq_nonneg (v a-v b))
    split_ifs at * <;> nlinarith only [hh]
  have hsum := Finset.sum_le_sum (fun a (_ : a∈(Finset.univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun b (_ : b∈(Finset.univ : Finset (Fin n))) => hp a b))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  have hpair := sameSquares_univ_upper (fun _ : Fin n => (0 : Fin 4)) v
  simp only [sameSquares,ite_true] at hpair
  have hmul := mul_le_mul_of_nonneg_left hpair hε.le
  have hs := supported_same_energy_upper B j v hv
  have hV : 0≤variance Finset.univ v := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have hbm := mul_le_mul_of_nonneg_right hb hV
  rw [hessian_eq_half_ordered_sum]
  change (1/2 : ℝ)*(∑ a,∑ b,if G.Adj a b then Real.cos (θ a-θ b)*(v a-v b)^2 else 0)≤_
  have he : (∑ a,∑ b,if G.Adj a b then Real.cos (θ a-θ b)*(v a-v b)^2 else 0)=
      ∑ a,∑ b,edge G a b*Real.cos (θ a-θ b)*(v a-v b)^2 := by
    simp only [edge,ite_mul,one_mul,zero_mul]
  rw [he]
  nlinarith only [hsum,hmul,hs,hbm]

theorem weak_row_error_energy {n : ℕ} (B : Finset (Fin n)) (u O R : Phase n)
    (ε : ℝ) (hε : 0≤ε) (hsmall : ε≤1) (hO : ∀ a,0≤O a)
    (hrow : ∀ a∈B,O a≤ε*(n : ℝ))
    (hsum : (∑ a,O a)≤16*(n : ℝ)*variance Finset.univ u)
    (hR : ∀ a∈B,|R a|≤2*O a+2*ε*((n : ℝ)*|u a|+∑ b,|u b|)) :
    variance B R≤160*ε*(n : ℝ)^2*variance Finset.univ u := by
  let U := ∑ a,|u a|
  let A := fun a => (n : ℝ)*|u a|+U
  have hn : (0 : ℝ)≤n := Nat.cast_nonneg n
  have hU : 0≤U := Finset.sum_nonneg (fun a _ => abs_nonneg _)
  have hV : 0≤variance Finset.univ u := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have hA (a : Fin n) : 0≤A a := by dsimp [A]; positivity
  have hUsq : U^2≤(n : ℝ)*variance Finset.univ u := abs_sum_sq_le_variance Finset.univ u
  have hOp (a : Fin n) (ha : a∈B) : (O a)^2≤ε*(n : ℝ)*O a := by
    have hh := mul_le_mul_of_nonneg_right (hrow a ha) (hO a)
    nlinarith only [hh]
  have hOB : (∑ a∈B,O a)≤∑ a,O a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun a _ _ => hO a)
  have hOs : (∑ a∈B,(O a)^2)≤16*ε*(n : ℝ)^2*variance Finset.univ u := by
    have hh := Finset.sum_le_sum (fun a ha => hOp a ha)
    simp only [← Finset.mul_sum] at hh
    have hm := mul_le_mul_of_nonneg_left (hOB.trans hsum) (show 0≤ε*(n : ℝ) by positivity)
    nlinarith only [hh,hm]
  have hAp (a : Fin n) : (A a)^2≤2*(n : ℝ)^2*(u a)^2+2*U^2 := by
    have hh := sq_nonneg ((n : ℝ)*|u a|-U)
    have he : |u a|^2=(u a)^2 := sq_abs _
    dsimp [A]
    nlinarith only [hh,he]
  have hAs : (∑ a∈B,(A a)^2)≤4*(n : ℝ)^2*variance Finset.univ u := by
    have hsub : (∑ a∈B,(A a)^2)≤∑ a,(A a)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun a _ _ => sq_nonneg _)
    have hh := Finset.sum_le_sum (fun a (_ : a∈(Finset.univ : Finset (Fin n))) => hAp a)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    have hm := mul_le_mul_of_nonneg_left hUsq hn
    change _≤2*(n : ℝ)^2*variance Finset.univ u+2*((n : ℝ)*U^2) at hh
    nlinarith only [hsub,hh,hm]
  have hRp (a : Fin n) (ha : a∈B) : (R a)^2≤8*(O a)^2+8*ε^2*(A a)^2 := by
    have hOa := hO a
    have hAa := hA a
    have hh := (sq_le_sq₀ (abs_nonneg (R a))
      (show 0≤2*O a+2*ε*A a by positivity)).mpr (hR a ha)
    rw [sq_abs] at hh
    nlinarith only [hh,sq_nonneg (2*O a-2*ε*A a)]
  have hRs := Finset.sum_le_sum (fun a ha => hRp a ha)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hRs
  have hAm := mul_le_mul_of_nonneg_left hAs (sq_nonneg ε)
  have hε2 : ε^2≤ε := by nlinarith only [hsmall,hε,mul_nonneg hε (sub_nonneg.mpr hsmall)]
  have hVm := mul_le_mul_of_nonneg_right hε2 (show 0≤(n : ℝ)^2*variance Finset.univ u by positivity)
  change variance B R≤_ at hRs
  nlinarith only [hRs,hOs,hAm,hVm]

theorem weak_shift_scale {n : ℕ} (hn : 0<n) (U ε F : ℝ) (hU : 0≤U)
    (hε : 0≤ε) (hF : (n : ℝ)^2/1024≤F) :
    (n : ℝ)*(960160*ε*(n : ℝ)*U/F)≤1000000000*ε*U := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hFp : 0<F := lt_of_lt_of_le (by positivity : (0 : ℝ)<(n : ℝ)^2/1024) hF
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hFp).mpr
  have hh := mul_le_mul_of_nonneg_right hF (show 0≤1000000000*ε*U by positivity)
  have hn0 := mul_nonneg (sq_nonneg (n : ℝ)) (mul_nonneg hε hU)
  nlinarith only [hh,hn0]

theorem weak_centering_energy {n : ℕ} (hn : 0<n) (B : Finset (Fin n))
    (W : Fin n → Fin n → ℝ) (j : Fin n → Fin 4) (u : Phase n) (s M : Fin 4 → ℝ)
    (U ε F : ℝ) (hU : 0≤U) (hUsq : U^2≤(n : ℝ)*variance Finset.univ u) (hε : 0≤ε) (hF : (n : ℝ)^2/1024≤F)
    (hW0 : ∀ a b,0≤W a b) (hW1 : ∀ a b,W a b≤1)
    (hs : ∀ a b,|QuarterSupport.pairSin a b*(s a-s b)|≤1)
    (hM : ∀ l k,|M l-M k|≤960160*ε*(n : ℝ)*U) :
    variance B (fun a => softLinearRow W j u s a-
      softLinearRow W j (fun b => u b-M (j b)/F) s a)≤
      1000000000000000000*ε^2*(n : ℝ)^2*variance Finset.univ u := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hFp : 0<F := lt_of_lt_of_le (by positivity : (0 : ℝ)<(n : ℝ)^2/1024) hF
  let D := 960160*ε*(n : ℝ)*U/F
  have hD : 0≤D := by dsimp [D]; positivity
  have hg (l k : Fin 4) : |M l/F-M k/F|≤D := by
    rw [← sub_div,abs_div,abs_of_pos hFp]
    exact div_le_div_of_nonneg_right (hM l k) hFp.le
  have hscale := weak_shift_scale hn U ε F hU hε hF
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
  have hVm := mul_le_mul_of_nonneg_left hUsq (show 0≤1000000000000000000*ε^2*(n : ℝ) by positivity)
  change variance B _≤_ at hsums
  nlinarith only [hsums,hm,hVm]


end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.weak_centering_energy
