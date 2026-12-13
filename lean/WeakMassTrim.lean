import NearMuZeroRepair
import OrderedMassDihedral

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray
open TinyTrial QuarterKernel.OrderedMass

noncomputable def weakRetained {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (ε : ℝ) : Finset (Fin n) :=
  B ∩ oppositeGoodSet G j ε

theorem weakRetained_subset {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (ε : ℝ) : weakRetained G B j ε ⊆ B := Finset.inter_subset_left

theorem weakRetained_row {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (ε : ℝ) (i : Fin n) (hi : i∈weakRetained G B j ε) :
    fullOppositeRow G j i≤ε*(n:ℝ) :=
  oppositeGoodSet_row G j ε i (Finset.mem_inter.mp hi).2

theorem weakRetained_dihedral {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j j' : Fin n → Fin 4) (ε : ℝ) (k : Fin 4) (b : Bool)
    (hj : ∀ i,j i=dihedralIndex k b (j' i)) :
    weakRetained G B j' ε=weakRetained G B j ε := by
  have hshift (l : Fin 4) : dihedralIndex k b (l+2)=dihedralIndex k b l+2 := by
    fin_cases k <;> cases b <;> fin_cases l <;> decide
  have he (i a : Fin n) : j a=j i+2 ↔ j' a=j' i+2 := by
    rw [hj a,hj i,← hshift]
    exact (dihedralIndex_bijective k b).1.eq_iff
  have hr (i : Fin n) : fullOppositeRow G j i=fullOppositeRow G j' i := by
    simp only [fullOppositeRow,he]
  simp only [weakRetained,oppositeGoodSet,hr]

theorem group_dihedral {n : ℕ} (B : Finset (Fin n)) (j j' : Fin n → Fin 4)
    (k : Fin 4) (b : Bool) (hj : ∀ i,j i=dihedralIndex k b (j' i)) (l : Fin 4) :
    group B j' l=group B j (dihedralIndex k b l) := by
  ext i
  simp only [group,Finset.mem_filter,hj,(dihedralIndex_bijective k b).1.eq_iff]

theorem weakRetained_group_dihedral {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j j' : Fin n → Fin 4) (ε : ℝ) (k : Fin 4) (b : Bool)
    (hj : ∀ i,j i=dihedralIndex k b (j' i)) (l : Fin 4) :
    group (weakRetained G B j' ε) j' l=
      group (weakRetained G B j ε) j (dihedralIndex k b l) := by
  rw [weakRetained_dihedral G B j j' ε k b hj,group_dihedral _ j j' k b hj l]

theorem full_to_main_opposite {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (a : Fin n) :
    fullOppositeRow G j a≤mainWeight G B j a (j a+2)+((outside B).card:ℝ) := by
  let f := fun i => if j i=j a+2 then edge G a i else 0
  have hh : (∑ i∈outside B,f i)≤((outside B).card:ℝ) := by
    calc
      _ ≤ ∑ _i∈outside B,(1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        dsimp only [f]
        split_ifs
        · exact edge_le_one G a i
        · norm_num
      _ = _ := by simp
  change (∑ i,f i)≤(∑ i∈B,f i)+_
  rw [← sum_main_add_outside B f]
  exact add_le_add le_rfl hh

theorem weakRetained_markov {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (ε : ℝ) :
    (ε*(n:ℝ)-((outside B).card:ℝ))*((B \ weakRetained G B j ε).card:ℝ)
      ≤oppositeCount G B j := by
  let D := B \ weakRetained G B j ε
  have hh (i : Fin n) (hi : i∈D) :
      ε*(n:ℝ)-((outside B).card:ℝ)≤mainWeight G B j i (j i+2) := by
    have hi' := Finset.mem_sdiff.mp hi
    have hg : ¬i∈oppositeGoodSet G j ε := fun hh => hi'.2 (Finset.mem_inter.mpr ⟨hi'.1,hh⟩)
    have hrow : ε*(n:ℝ)<fullOppositeRow G j i := lt_of_not_ge
      (fun h => hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    linarith only [hrow,full_to_main_opposite G B j i]
  calc
    _ = ∑ _i∈D,(ε*(n:ℝ)-((outside B).card:ℝ)) := by
      simp only [Finset.sum_const,nsmul_eq_mul,D,mul_comm]
    _ ≤ ∑ i∈D,mainWeight G B j i (j i+2) := Finset.sum_le_sum hh
    _ ≤ ∑ i∈B,mainWeight G B j i (j i+2) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun i _ _=>mainWeight_nonneg G B j i _)
    _ = _ := rfl

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.weakRetained_group_dihedral
#print axioms KuramotoCore.Round12.WeakStray.weakRetained_markov
