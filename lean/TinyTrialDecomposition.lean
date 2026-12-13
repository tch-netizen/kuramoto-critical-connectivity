import TinyTrialDefs

open scoped BigOperators

namespace KuramotoCore.Round12.TinyTrial

private theorem cos_sub_swap (x y : ℝ) : Real.cos (x-y)=Real.cos (y-x) := by
  rw [Real.cos_sub,Real.cos_sub]
  ring

theorem ordered_hessian_eq {n : ℕ} (G : Graph n) (θ v : Phase n) :
    (∑ a, ∑ b, edge G a b*Real.cos (θ a-θ b)*(v a-v b)^2) =
      2*hessianForm G θ v := by
  classical
  have he := HessianSufficiency.edge_sum_eq_half G
    (fun a b => Real.cos (θ a-θ b)*(v a-v b)^2)
    (fun a b => by dsimp only; rw [cos_sub_swap]; ring)
  have hf : (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then
      Real.cos (θ a-θ b)*(v a-v b)^2 else 0) =
      (∑ a, ∑ b, edge G a b*Real.cos (θ a-θ b)*(v a-v b)^2) := by
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    unfold edge
    split_ifs <;> ring
  rw [hf] at he
  change hessianForm G θ v = _ at he
  linarith

theorem ordered_pair_split {n : ℕ} (B : Finset (Fin n)) (f : Fin n → Fin n → ℝ)
    (hsymm : ∀ a b, f a b=f b a) :
    (∑ a, ∑ b, f a b) = (∑ a ∈ B, ∑ b ∈ B, f a b)+
      2*(∑ e ∈ outside B, ∑ a ∈ B, f e a)+
      (∑ e ∈ outside B, ∑ g ∈ outside B, f e g) := by
  classical
  have hsum (g : Fin n → ℝ) : (∑ a, g a)=(∑ a ∈ B, g a)+(∑ a ∈ outside B, g a) := by
    simpa only [outside,Finset.compl_eq_univ_sdiff] using (Finset.sum_add_sum_compl B g).symm
  rw [hsum (fun a => ∑ b, f a b)]
  simp_rw [hsum,Finset.sum_add_distrib]
  have hc : (∑ a ∈ B, ∑ e ∈ outside B, f a e)=(∑ e ∈ outside B, ∑ a ∈ B, f e a) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    apply Finset.sum_congr rfl
    intro a ha
    exact hsymm a e
  rw [hc]
  ring

/-- The three ordered contributions are exactly twice the sum of two
physical Hessian forms, so their total is nonnegative at every local minimum. -/
theorem localMinimum_split_nonneg {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (t : Phase n) :
    0 ≤ mainForm G θ B j t+crossForm G θ α B j t+strayForm G θ α B := by
  classical
  let vr := realDirection θ α B j t
  let vi := imagDirection θ α B j t
  let F := fun a b => edge G a b*Real.cos (θ a-θ b)*((vr a-vr b)^2+(vi a-vi b)^2)
  have hF : 0 ≤ ∑ a, ∑ b, F a b := by
    have he : (∑ a, ∑ b, F a b)=
        (∑ a, ∑ b, edge G a b*Real.cos (θ a-θ b)*(vr a-vr b)^2)+
        (∑ a, ∑ b, edge G a b*Real.cos (θ a-θ b)*(vi a-vi b)^2) := by
      simp only [F,mul_add,Finset.sum_add_distrib]
    rw [he,ordered_hessian_eq,ordered_hessian_eq]
    exact add_nonneg (mul_nonneg (by norm_num) (localMinimum_hessian_nonneg G h vr))
      (mul_nonneg (by norm_num) (localMinimum_hessian_nonneg G h vi))
  have hsplit := ordered_pair_split B F (fun a b => by
    dsimp [F]
    rw [edge_symm G a b,cos_sub_swap]
    ring)
  have hm : (∑ a ∈ B, ∑ b ∈ B, F a b)=mainForm G θ B j t := by
    unfold mainForm
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    simp [F,vr,vi,realDirection,imagDirection,ha,hb,mainRe,mainIm,QuarterTrial.pairSquare]
  have hc : 2*(∑ e ∈ outside B, ∑ a ∈ B, F e a)=crossForm G θ α B j t := by
    unfold crossForm
    congr 1
    apply Finset.sum_congr rfl
    intro e he
    apply Finset.sum_congr rfl
    intro a ha
    have heB : e∉B := (Finset.mem_sdiff.mp he).2
    simp [F,vr,vi,realDirection,imagDirection,ha,heB]
  have hs : (∑ e ∈ outside B, ∑ f ∈ outside B, F e f)=strayForm G θ α B := by
    unfold strayForm
    apply Finset.sum_congr rfl
    intro e he
    apply Finset.sum_congr rfl
    intro f hf
    have heB : e∉B := (Finset.mem_sdiff.mp he).2
    have hfB : f∉B := (Finset.mem_sdiff.mp hf).2
    simp [F,vr,vi,realDirection,imagDirection,heB,hfB]
  rwa [hsplit,hm,hc,hs] at hF

theorem strayForm_upper {n : ℕ} (G : Graph n) (θ : Phase n) (α : ℝ)
    (B : Finset (Fin n)) :
    strayForm G θ α B ≤ 4*((outside B).card:ℝ)^2 := by
  classical
  have hpair (e f : Fin n) : edge G e f*Real.cos (θ e-θ f)*
      ((Real.cos (θ e-α)-Real.cos (θ f-α))^2+
        (Real.sin (θ e-α)-Real.sin (θ f-α))^2) ≤ 4 := by
    have hw : edge G e f*Real.cos (θ e-θ f) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Real.cos_le_one _) (edge_nonneg G e f)).trans
        (by simpa using edge_le_one G e f)
    have hd : (Real.cos (θ e-α)-Real.cos (θ f-α))^2+
        (Real.sin (θ e-α)-Real.sin (θ f-α))^2 ≤ 4 := by
      have he := Real.cos_sub (θ e-α) (θ f-α)
      have hl := Real.neg_one_le_cos ((θ e-α)-(θ f-α))
      nlinarith [Real.sin_sq_add_cos_sq (θ e-α),Real.sin_sq_add_cos_sq (θ f-α)]
    exact (mul_le_mul_of_nonneg_right hw (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      (by simpa using hd)
  calc
    _ ≤ ∑ e ∈ outside B, ∑ f ∈ outside B, (4:ℝ) :=
      Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun f _ => hpair e f))
    _ = _ := by simp; ring

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.localMinimum_split_nonneg
#print axioms KuramotoCore.Round12.TinyTrial.strayForm_upper
