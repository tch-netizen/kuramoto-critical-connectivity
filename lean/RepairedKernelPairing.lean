import QuarterCyclePairSum

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

theorem soft_linear_pairing_identity {n : ℕ} (W : Fin n → Fin n → ℝ)
    (hW : ∀ a b,W a b=W b a) (j : Fin n → Fin 4) (p v : Phase n) (s : Fin 4 → ℝ) :
    (∑ a,v a*softLinearRow W j p s a)=
      (1/2 : ℝ)*∑ a,∑ b,-W a b*QuarterSupport.pairSin (j a) (j b)*(p a-p b)*
        (s (j a)-s (j b))*(v a-v b) := by
  let K := fun a b => -W a b*QuarterSupport.pairSin (j a) (j b)*(p a-p b)*(s (j a)-s (j b))
  have hK : ∀ a b,K b a= -K a b := by
    intro a b
    dsimp [K]
    rw [hW b a,quarter_pairSin_skew]
    ring
  have hrow (a : Fin n) : (∑ b,K a b)=softLinearRow W j p s a := by
    unfold softLinearRow
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _hb
    dsimp [K]
    ring
  have hh := skew_difference_sum K hK v
  simp_rw [hrow] at hh
  exact hh.symm

theorem repaired_kernel_pairing {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (p q v : Phase n) (s r : Fin 4 → ℝ)
    (hv : ∀ a∈B,v a=r (j a)*q a) :
    (∑ a∈B,v a*softLinearRow (repairedKernel G B j V) j p s a)=
      parentLinearPairing (retainedQuarterVertices B j) V
        (fun _ a => p a.val) (fun _ a => q a.val) s r := by
  let W := repairedKernel G B j V
  let f := fun a b => -W a b*QuarterSupport.pairSin (j a) (j b)*(p a-p b)*
    (s (j a)-s (j b))*(v a-v b)
  have hW : ∀ a b,W a b=W b a := repairedKernel_symm G B j V
  have hright : ∀ b,b∉B→∀ a,W a b=0 := fun b hb a => repairedKernel_outside G B j V a b hb
  have hleft : ∀ a,a∉B→∀ b,W a b=0 := by
    intro a ha b
    rw [hW a b,hright a ha b]
  have hrow (a : Fin n) (ha : a∉B) : softLinearRow W j p s a=0 := by
    unfold softLinearRow
    simp only [hleft a ha,zero_mul,Finset.sum_const_zero,neg_zero]
  have hrestrict : (∑ a∈B,v a*softLinearRow W j p s a)=∑ a,v a*softLinearRow W j p s a := by
    apply Finset.sum_subset (Finset.subset_univ B)
    intro a _ha hb
    rw [hrow a hb,mul_zero]
  rw [hrestrict,soft_linear_pairing_identity W hW]
  change (1/2 : ℝ)*(∑ a,∑ b,f a b)=_
  have hf : ∀ a b,f a b=f b a := by
    intro a b
    dsimp [f]
    rw [hW b a,quarter_pairSin_skew]
    ring
  have hz : ∀ a b,¬adjacent (j a) (j b)→f a b=0 := by
    intro a b hab
    dsimp [f]
    rw [quarter_pairSin_zero_of_not_adjacent _ _ hab]
    ring
  rw [full_pair_sum_retained B f
    (fun a ha b => by dsimp [f]; rw [hleft a ha b]; ring)
    (fun b hb a => by dsimp [f]; rw [hright b hb a]; ring),
    retained_adjacent_cycle_sum B j f hf hz]
  unfold parentLinearPairing
  apply Finset.sum_congr rfl
  intro l _hl
  apply Finset.sum_congr rfl
  intro a _ha
  apply Finset.sum_congr rfl
  intro b _hb
  have ha := Finset.mem_filter.mp a.property
  have hb := Finset.mem_filter.mp b.property
  dsimp [f,W]
  rw [repairedKernel_forward G B j V l a b,hv a.val ha.1,hv b.val hb.1,ha.2,hb.2,
    quarter_pairSin_forward]
  ring

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.repaired_kernel_pairing
