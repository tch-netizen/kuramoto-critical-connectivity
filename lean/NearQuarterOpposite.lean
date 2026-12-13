import TinyMainAggregation

open scoped BigOperators

namespace KuramotoCore.Round12.TinyTrial

theorem sameSquares_univ_upper {n : ℕ} (j : Fin n → Fin 4) (t : Phase n) :
    sameSquares Finset.univ j t≤2*(n : ℝ)*variance Finset.univ t := by
  have hsum : sameSquares Finset.univ j t≤∑ a,∑ b,(t a-t b)^2 := by
    unfold sameSquares
    apply Finset.sum_le_sum
    intro a ha
    apply Finset.sum_le_sum
    intro b hb
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have hid : (∑ a,∑ b,(t a-t b)^2)=
      2*(n : ℝ)*variance Finset.univ t-2*(∑ a,t a)^2 := by
    have he (a b : Fin n) : (t a-t b)^2=(t a)^2+(t b)^2-2*t a*t b := by ring
    simp_rw [he]
    unfold variance
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul,Finset.card_univ,Fintype.card_fin]
    ring
  rw [hid] at hsum
  nlinarith only [hsum,sq_nonneg (∑ a,t a)]

/-- Uniform near-quarter phases at a genuine physical local minimum have only
quadratically many opposite-label edges. The count is ordered. -/
theorem localMinimum_oppositeCount_le_variance {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (t : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+t a+(2*Real.pi)*(m a : ℝ))
    (ht : ∀ a,|t a|≤1/50) :
    oppositeCount G Finset.univ j≤3*(n : ℝ)*variance Finset.univ t := by
  have hb := mainForm_aggregate_bound G h α Finset.univ j m t hθ (fun a _ => ht a)
  have hpos := localMinimum_split_nonneg G h α Finset.univ j t
  simp only [crossForm,strayForm,outside,Finset.sdiff_self,Finset.sum_empty,
    mul_zero,add_zero] at hpos
  simp only [boundary,outside,Finset.sdiff_self,Finset.sum_empty,mul_zero] at hb
  simp only [Finset.sum_const_zero,mul_zero,add_zero] at hb
  have hs := sameSquares_univ_upper j t
  have ha : 0≤edgeAdjacentSquares G Finset.univ j t := by
    unfold edgeAdjacentSquares
    apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro b hb
    split_ifs
    · exact mul_nonneg (edge_nonneg G a b) (sq_nonneg _)
    · exact le_rfl
  have hV : 0≤(n : ℝ)*variance Finset.univ t := mul_nonneg (Nat.cast_nonneg n)
    (Finset.sum_nonneg (fun a _ => sq_nonneg (t a)))
  nlinarith only [hb,hpos,hs,ha,hV]

theorem variance_univ_of_uniform {n : ℕ} (t : Phase n) (ε : ℝ)
    (hε : 0≤ε) (ht : ∀ a,|t a|≤ε) : variance Finset.univ t≤ε^2*(n : ℝ) := by
  unfold variance
  calc
    _ ≤ ∑ _a : Fin n,ε^2 := by
      apply Finset.sum_le_sum
      intro a ha
      have hh := sq_le_sq₀ (abs_nonneg (t a)) hε |>.mpr (ht a)
      simpa only [sq_abs] using hh
    _ = _ := by simp; ring

theorem finite_markov_bound {n : ℕ} (f : Fin n → ℝ) (hf : ∀ a,0≤f a) (τ : ℝ) :
    τ*((Finset.univ.filter (fun a => τ<f a)).card : ℝ)≤∑ a,f a := by
  classical
  let B := Finset.univ.filter (fun a => τ<f a)
  have hsum : (∑ a ∈ B,τ)≤∑ a ∈ B,f a := Finset.sum_le_sum
    (fun a ha => le_of_lt (Finset.mem_filter.mp ha).2)
  have hfull : (∑ a ∈ B,f a)≤∑ a,f a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun a _ _ => hf a)
  have he : (∑ _a ∈ B,τ)=τ*(B.card : ℝ) := by simp; ring
  rw [he] at hsum
  exact hsum.trans hfull

noncomputable def fullOppositeRow {n : ℕ} (G : Graph n) (j : Fin n → Fin 4) (a : Fin n) : ℝ :=
  ∑ b,if j b=j a+2 then edge G a b else 0

theorem fullOppositeRow_nonneg {n : ℕ} (G : Graph n) (j : Fin n → Fin 4) (a : Fin n) :
    0≤fullOppositeRow G j a := by
  unfold fullOppositeRow
  apply Finset.sum_nonneg
  intro b hb
  split_ifs
  · exact edge_nonneg G a b
  · exact le_rfl

/-- Trimming vertices with more than εn opposite neighbors removes at most3εn
vertices under uniform phase localization. No graphon compactness is used. -/
theorem localMinimum_opposite_trim_card {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (t : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+t a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0<ε) (hεsmall : ε≤1/50) (ht : ∀ a,|t a|≤ε) :
    ((Finset.univ.filter (fun a => ε*(n : ℝ)<fullOppositeRow G j a)).card : ℝ)≤3*ε*(n : ℝ) := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hO := localMinimum_oppositeCount_le_variance G h α j m t hθ
    (fun a => (ht a).trans hεsmall)
  have hV := variance_univ_of_uniform t ε hε.le ht
  have hmark := finite_markov_bound (fullOppositeRow G j) (fullOppositeRow_nonneg G j) (ε*(n : ℝ))
  have hsum : (∑ a,fullOppositeRow G j a)=oppositeCount G Finset.univ j := rfl
  rw [hsum] at hmark
  have hmul := mul_le_mul_of_nonneg_left hV (show 0≤3*(n : ℝ) by positivity)
  apply (mul_le_mul_left (show 0<ε*(n : ℝ) by positivity)).mp
  nlinarith only [hmark,hO,hmul]

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.localMinimum_oppositeCount_le_variance
#print axioms KuramotoCore.Round12.TinyTrial.localMinimum_opposite_trim_card

