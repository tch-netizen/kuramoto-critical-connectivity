import QuarterCliqueProfile
import QuarterPhysicalSoftBudget

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

theorem outside_pair_square_bound {n : ℕ} (B : Finset (Fin n)) (u : Phase n) :
    (∑ a ∈ outside B,∑ b,(u a-u b)^2)≤
      2*(n : ℝ)*variance (outside B) u+2*((outside B).card : ℝ)*variance Finset.univ u := by
  have hp : (∑ a ∈ outside B,∑ b,(u a-u b)^2)≤
      ∑ a ∈ outside B,∑ b,2*((u a)^2+(u b)^2) := by
    apply Finset.sum_le_sum
    intro a _ha
    exact Finset.sum_le_sum (fun b _ => by nlinarith only [sq_nonneg (u a+u b)])
  have he : (∑ a ∈ outside B,∑ b,2*((u a)^2+(u b)^2))=
      2*(n : ℝ)*variance (outside B) u+2*((outside B).card : ℝ)*variance Finset.univ u := by
    unfold variance
    simp only [Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    ring
  exact hp.trans_eq he

theorem symmetric_trim_dirichlet_bound {n : ℕ} (B : Finset (Fin n)) (u : Phase n)
    (W : Fin n → Fin n → ℝ) (hW0 : ∀ a b,0≤W a b) (hW1 : ∀ a b,W a b≤1)
    (hWs : ∀ a b,W a b=W b a) :
    (1/2 : ℝ)*(∑ a,∑ b,W a b*(u a-u b)^2)≤
      (1/2 : ℝ)*(∑ a ∈ B,∑ b ∈ B,W a b*(u a-u b)^2)+
      2*(n : ℝ)*variance (outside B) u+2*((outside B).card : ℝ)*variance Finset.univ u := by
  let f := fun a b => W a b*(u a-u b)^2
  have hf0 (a b : Fin n) : 0≤f a b := mul_nonneg (hW0 a b) (sq_nonneg _)
  have hfs (a b : Fin n) : f a b=f b a := by
    dsimp [f]
    rw [hWs a b]
    ring
  have hswap : (∑ a ∈ B,∑ b ∈ outside B,f a b)=(∑ a ∈ outside B,∑ b ∈ B,f a b) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _ha
    exact Finset.sum_congr rfl (fun b _ => hfs b a)
  have hcross : (∑ a ∈ B,∑ b ∈ outside B,f a b)≤∑ a ∈ outside B,∑ b,f a b := by
    rw [hswap]
    apply Finset.sum_le_sum
    intro a _ha
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun b _ _ => hf0 a b)
  have hbad : (∑ a ∈ outside B,∑ b,f a b)≤∑ a ∈ outside B,∑ b,(u a-u b)^2 := by
    apply Finset.sum_le_sum
    intro a _ha
    exact Finset.sum_le_sum (fun b _ => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hW1 a b) (sq_nonneg (u a-u b)))
  have he := full_minus_retained_pair_sum B f
  have hs := outside_pair_square_bound B u
  change (1/2 : ℝ)*(∑ a,∑ b,f a b)≤(1/2 : ℝ)*(∑ a ∈ B,∑ b ∈ B,f a b)+
    2*(n : ℝ)*variance (outside B) u+2*((outside B).card : ℝ)*variance Finset.univ u
  nlinarith only [hcross,hbad,he,hs]

theorem same_retained_pair_sum {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (f : Fin n → Fin n → ℝ) :
    (∑ l,∑ a : retainedQuarterVertices B j l,∑ b : retainedQuarterVertices B j l,f a.val b.val)=
      ∑ a ∈ B,∑ b ∈ B,if j a=j b then f a b else 0 := by
  classical
  have he (l : Fin 4) :
      (∑ a : retainedQuarterVertices B j l,∑ b : retainedQuarterVertices B j l,f a.val b.val)=
        ∑ a ∈ group B j l,∑ b ∈ group B j l,f a b := by
    calc
      _ = ∑ a : retainedQuarterVertices B j l,∑ b ∈ group B j l,f a.val b := by
        apply Finset.sum_congr rfl
        intro a _ha
        exact retainedQuarter_function_sum B j l (f a.val)
      _ = _ := retainedQuarter_function_sum B j l (fun a => ∑ b ∈ group B j l,f a b)
  simp_rw [he]
  simp only [group,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _ha
  simp [eq_comm]

theorem retained_same_dirichlet_le_clique {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (u : Phase n) :
    (1/2 : ℝ)*(∑ a ∈ B,∑ b ∈ B,if j a=j b then edge G a b*(u a-u b)^2 else 0)≤
      retainedCliqueEnergy B j u := by
  unfold retainedCliqueEnergy
  rw [same_retained_pair_sum B j (fun a b => (u a-u b)^2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ)≤1/2)
  apply Finset.sum_le_sum
  intro a _ha
  apply Finset.sum_le_sum
  intro b _hb
  split_ifs
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right (edge_le_one G a b) (sq_nonneg (u a-u b))
  · exact le_rfl

theorem physical_same_dirichlet_le_retained_clique {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/50) (hu : ∀ a,|u a|≤ε) :
    samePhaseDirichlet G j u≤retainedCliqueEnergy (oppositeGoodSet G j ε) j u+
      12*ε*(n : ℝ)*variance Finset.univ u := by
  classical
  let B := oppositeGoodSet G j ε
  let W := fun a b => if j a=j b then edge G a b else 0
  have hW0 : ∀ a b,0≤W a b := by intro a b; dsimp [W]; split_ifs; exact edge_nonneg G a b; exact le_rfl
  have hW1 : ∀ a b,W a b≤1 := by intro a b; dsimp [W]; split_ifs; exact edge_le_one G a b; norm_num
  have hWs : ∀ a b,W a b=W b a := by
    intro a b
    dsimp [W]
    by_cases hh : j a=j b
    · rw [if_pos hh,if_pos hh.symm,edge_symm G a b]
    · rw [if_neg hh,if_neg (Ne.symm hh)]
  have hh := symmetric_trim_dirichlet_bound B u W hW0 hW1 hWs
  simp only [W,ite_mul,zero_mul] at hh
  have hclique := retained_same_dirichlet_le_clique G B j u
  have he := (localMinimum_goodSet_energy hn G h α j m u hθ ε hε.le hsmall hu).1
  have hb := localMinimum_goodSet_card hn G h α j m u hθ ε hε hsmall hu
  have hV : 0≤variance Finset.univ u := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have he' := mul_le_mul_of_nonneg_left he (show 0≤2*(n : ℝ) by positivity)
  have hb' := mul_le_mul_of_nonneg_right hb (mul_nonneg (by norm_num : (0 : ℝ)≤2) hV)
  unfold samePhaseDirichlet
  nlinarith only [hh,hclique,he',hb']

theorem physical_clique_soft_budget {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/50) (hu : ∀ a,|u a|≤ε) :
    hessianForm G θ (fun a => QuarterSupport.quarterCos (j a))≤
      retainedCliqueEnergy (oppositeGoodSet G j ε) j u+14*ε*(n : ℝ)*variance Finset.univ u ∧
    hessianForm G θ (fun a => QuarterSupport.quarterSin (j a))≤
      retainedCliqueEnergy (oppositeGoodSet G j ε) j u+14*ε*(n : ℝ)*variance Finset.univ u := by
  have hd := physical_two_soft_diagonals_upper G h α j m u hθ ε hε.le hsmall hu
  have hs := physical_same_dirichlet_le_retained_clique hn G h α j m u hθ ε hε hsmall hu
  constructor <;> linarith only [hd.1,hd.2,hs]

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.physical_clique_soft_budget
