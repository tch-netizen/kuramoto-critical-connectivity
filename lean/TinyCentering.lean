import TinyTrialDefs
import TinyQuarterLocalization

open scoped BigOperators

namespace KuramotoCore.Round12.TinyTrial

noncomputable def center {n : ℕ} (B : Finset (Fin n)) (u : Phase n) : ℝ :=
  (∑ a ∈ B, u a)/(B.card:ℝ)

theorem center_mul {n : ℕ} (B : Finset (Fin n)) (u : Phase n) (hB : 0<B.card) :
    (B.card:ℝ)*center B u=∑ a ∈ B, u a := by
  have hB0 : (B.card:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hB
  unfold center
  field_simp

theorem center_sum_zero {n : ℕ} (B : Finset (Fin n)) (u : Phase n) (hB : 0<B.card) :
    (∑ a ∈ B, (u a-center B u))=0 := by
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,center_mul B u hB,sub_self]

theorem center_abs_mul_le {n : ℕ} (B : Finset (Fin n)) (u : Phase n) (hB : 0<B.card) :
    (B.card:ℝ)*|center B u| ≤ ∑ a, |u a| := by
  have hs := Finset.abs_sum_le_sum_abs (s:=B) (f:=u)
  have he := center_mul B u hB
  rw [← he,abs_mul,abs_of_nonneg (Nat.cast_nonneg B.card)] at hs
  exact hs.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
    (fun _ _ _ => abs_nonneg _))

theorem centered_variance_le {n : ℕ} (B : Finset (Fin n)) (u : Phase n) (hB : 0<B.card) :
    variance B (fun a => u a-center B u) ≤ ∑ a, (u a)^2 := by
  have he := center_mul B u hB
  have hid : variance B (fun a => u a-center B u) =
      (∑ a ∈ B, (u a)^2)-(B.card:ℝ)*(center B u)^2 := by
    unfold variance
    have ht (a : Fin n) : (u a-center B u)^2 =
        (u a)^2-2*center B u*u a+(center B u)^2 := by ring
    simp_rw [ht]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul]
    rw [← he]
    ring
  have hp := mul_nonneg (Nat.cast_nonneg B.card : (0:ℝ)≤_) (sq_nonneg (center B u))
  have hs : (∑ a ∈ B, (u a)^2) ≤ ∑ a, (u a)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun _ _ _ => sq_nonneg _)
  linarith only [hid,hp,hs]

theorem abs_sum_sq_le_variance {n : ℕ} (B : Finset (Fin n)) (t : Phase n) :
    (∑ a ∈ B, |t a|)^2 ≤ (n:ℝ)*variance B t := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq B (fun a => |t a|) (fun _ => (1:ℝ))
  simp only [mul_one,sq_abs,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  have hcard : (B.card:ℝ)≤n := by
    exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
  have hp := mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg (fun a (_ : a∈B) => sq_nonneg (t a)))
  unfold variance
  nlinarith only [hc,hp]

theorem outside_card_add {n : ℕ} (B : Finset (Fin n)) :
    (outside B).card+B.card=n := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
  simpa [outside] using h

theorem group_card_compare {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4) (l : Fin 4) :
    (group Finset.univ j l).card ≤ (group B j l).card+(outside B).card ∧
    (group B j l).card ≤ (group Finset.univ j l).card := by
  classical
  constructor
  · have hs : group Finset.univ j l ⊆ group B j l ∪ outside B := by
      intro a ha
      have haj : j a=l := (Finset.mem_filter.mp ha).2
      by_cases haB : a∈B
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haB,haj⟩)
      · exact Finset.mem_union_right _ (by simp [outside,haB])
    exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  · apply Finset.card_le_card
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.centered_variance_le
#print axioms KuramotoCore.Round12.TinyTrial.group_card_compare
