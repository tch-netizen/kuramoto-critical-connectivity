import TypedParentPairing

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

theorem retained_grouped_pair_sum {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (f : Fin n → Fin n → ℝ) :
    (∑ l,∑ k,∑ a : retainedQuarterVertices B j l,∑ b : retainedQuarterVertices B j k,f a.val b.val)=
      ∑ a∈B,∑ b∈B,f a b := by
  have he (l : Fin 4) :
      (∑ k,∑ a : retainedQuarterVertices B j l,∑ b : retainedQuarterVertices B j k,f a.val b.val)=
        ∑ a : retainedQuarterVertices B j l,∑ b∈B,f a.val b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _ha
    exact retained_grouped_sum B j (f a.val)
  simp_rw [he]
  exact retained_grouped_sum B j (fun a => ∑ b∈B,f a b)

theorem retained_symmetric_block {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (f : Fin n → Fin n → ℝ) (hf : ∀ a b,f a b=f b a) (l k : Fin 4) :
    (∑ a : retainedQuarterVertices B j l,∑ b : retainedQuarterVertices B j k,f a.val b.val)=
      ∑ b : retainedQuarterVertices B j k,∑ a : retainedQuarterVertices B j l,f b.val a.val := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _hb
  exact Finset.sum_congr rfl (fun a _ => hf a.val b.val)

theorem retained_adjacent_cycle_sum {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (f : Fin n → Fin n → ℝ) (hf : ∀ a b,f a b=f b a)
    (hzero : ∀ a b,¬adjacent (j a) (j b)→f a b=0) :
    (1/2 : ℝ)*(∑ a∈B,∑ b∈B,f a b)=
      ∑ l,∑ a : retainedQuarterVertices B j l,∑ b : retainedQuarterVertices B j (l+1),f a.val b.val := by
  let Q := fun l k => ∑ a : retainedQuarterVertices B j l,∑ b : retainedQuarterVertices B j k,f a.val b.val
  have hQs : ∀ l k,Q l k=Q k l := retained_symmetric_block B j f hf
  have hQz (l k : Fin 4) (hk : ¬adjacent l k) : Q l k=0 := by
    apply Finset.sum_eq_zero
    intro a _ha
    apply Finset.sum_eq_zero
    intro b _hb
    apply hzero
    rw [(Finset.mem_filter.mp a.property).2,(Finset.mem_filter.mp b.property).2]
    exact hk
  have hQ (l k : Fin 4) : Q l k=if adjacent l k then Q l k else 0 := by
    by_cases hh : adjacent l k <;> simp [hh,hQz l k]
  rw [← retained_grouped_pair_sum B j f]
  change (1/2 : ℝ)*(∑ l,∑ k,Q l k)=∑ l,Q l (l+1)
  have he : (∑ l,∑ k,Q l k)=∑ l,∑ k,if adjacent l k then Q l k else 0 :=
    Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => hQ l k))
  rw [he,four_adjacent_quotient_identity Q hQs,fin4_quotient_sum]
  rfl

theorem full_pair_sum_retained {n : ℕ} (B : Finset (Fin n)) (f : Fin n → Fin n → ℝ)
    (hleft : ∀ a,a∉B→∀ b,f a b=0) (hright : ∀ b,b∉B→∀ a,f a b=0) :
    (∑ a,∑ b,f a b)=∑ a∈B,∑ b∈B,f a b := by
  have hin (a : Fin n) : (∑ b,f a b)=∑ b∈B,f a b := by
    symm
    exact Finset.sum_subset (Finset.subset_univ B) (fun b _ hb => hright b hb a)
  simp_rw [hin]
  symm
  apply Finset.sum_subset (Finset.subset_univ B)
  intro a _ha hb
  exact Finset.sum_eq_zero (fun b _ => hleft a hb b)

theorem quarter_pairSin_zero_of_not_adjacent (l k : Fin 4) (h : ¬adjacent l k) :
    QuarterSupport.pairSin l k=0 := by
  fin_cases l <;> fin_cases k <;> norm_num [adjacent,QuarterSupport.pairSin,
    QuarterSupport.quarterCos,QuarterSupport.quarterSin,Fin.ext_iff] at *

theorem quarter_pairSin_forward (l : Fin 4) : QuarterSupport.pairSin l (l+1)= -1 := by
  fin_cases l <;> norm_num [QuarterSupport.pairSin,QuarterSupport.quarterCos,
    QuarterSupport.quarterSin,Fin.add_def]

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.retained_adjacent_cycle_sum
