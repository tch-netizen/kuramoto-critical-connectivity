import QuarterCliqueSoftBudget

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

theorem quarter_cosine_upper (a b : Fin 4) (d ε : ℝ)
    (_hε : 0≤ε) (hd : |d|≤2*ε) :
    QuarterSupport.pairCos a b*Real.cos d-QuarterSupport.pairSin a b*Real.sin d≤
      (if a=b then (1 : ℝ) else 0)+2*ε := by
  have hs := abs_le.mp ((Real.abs_sin_le_abs (x:=d)).trans hd)
  have hc := Real.cos_le_one d
  have hl := (abs_le.mp ((Round12.QuarterOffsets.cos_difference_le d 0).trans
    (by simpa only [sub_zero] using hd))).1
  simp only [Real.cos_zero] at hl
  fin_cases a <;> fin_cases b <;>
    norm_num [QuarterSupport.pairCos,QuarterSupport.pairSin,
      QuarterSupport.quarterCos,QuarterSupport.quarterSin] <;>
    linarith only [hs.1,hs.2,hc,hl]

theorem supported_same_energy_upper {n : ℕ} (B : Finset (Fin n))
    (j : Fin n → Fin 4) (v : Phase n) (hv : ∀ a,a∉B→v a=0) :
    (1/2 : ℝ)*(∑ a,∑ b,if j a=j b then (v a-v b)^2 else 0)≤
      retainedCliqueEnergy B j v+2*((outside B).card : ℝ)*variance Finset.univ v := by
  classical
  let W := fun a b => if j a=j b then (1 : ℝ) else 0
  have hW0 : ∀ a b,0≤W a b := by intro a b; dsimp [W]; split_ifs <;> norm_num
  have hW1 : ∀ a b,W a b≤1 := by intro a b; dsimp [W]; split_ifs <;> norm_num
  have hWs : ∀ a b,W a b=W b a := by
    intro a b
    dsimp [W]
    by_cases hh : j a=j b
    · rw [if_pos hh,if_pos hh.symm]
    · rw [if_neg hh,if_neg (Ne.symm hh)]
  have he := symmetric_trim_dirichlet_bound B v W hW0 hW1 hWs
  have hz : variance (outside B) v=0 := by
    apply Finset.sum_eq_zero
    intro a ha
    have hn : a∉B := (Finset.mem_sdiff.mp ha).2
    rw [hv a hn]
    norm_num
  rw [hz,mul_zero,add_zero] at he
  simp only [W,ite_mul,one_mul,zero_mul] at he
  unfold retainedCliqueEnergy
  rw [same_retained_pair_sum B j (fun a b => (v a-v b)^2)]
  exact he

theorem physical_hard_budget {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/50) (hu : ∀ a,|u a|≤ε)
    (v : Phase n) (hv : ∀ a,a∉oppositeGoodSet G j ε→v a=0) :
    hessianForm G θ v≤retainedCliqueEnergy (oppositeGoodSet G j ε) j v+
      8*ε*(n : ℝ)*variance Finset.univ v := by
  classical
  let B := oppositeGoodSet G j ε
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
  have hb := localMinimum_goodSet_card hn G h α j m u hθ ε hε hsmall hu
  have hV : 0≤variance Finset.univ v := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have hbm := mul_le_mul_of_nonneg_right hb hV
  rw [hessian_eq_half_ordered_sum]
  change (1/2 : ℝ)*(∑ a,∑ b,if G.Adj a b then Real.cos (θ a-θ b)*(v a-v b)^2 else 0)≤_
  have he : (∑ a,∑ b,if G.Adj a b then Real.cos (θ a-θ b)*(v a-v b)^2 else 0)=
      ∑ a,∑ b,edge G a b*Real.cos (θ a-θ b)*(v a-v b)^2 := by
    simp only [edge,ite_mul,one_mul,zero_mul]
  rw [he]
  nlinarith only [hsum,hmul,hs,hbm]

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.physical_hard_budget
