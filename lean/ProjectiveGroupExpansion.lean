import ProjectivePhysicalMoments
import ProjectiveMomentExpansion
import ProjectiveDegreeEnvelope

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.Projective

open ProjectiveMoments

def groupMoment {n : ℕ} (j : Fin n → Fin 4) (w a : Phase n) (r : Fin 4) (k : ℕ) : ℝ :=
  moment (quarterSet j r) w a k

def rawNonoppositeSum {n : ℕ} (j : Fin n → Fin 4) (w a : Phase n) : ℝ :=
  ∑ i,∑ l, if j l=j i+2 then 0 else w i*w l*numerator (j i) (j l) 0 (a i) (a l)

theorem fin4_sum (f : Fin 4 → ℝ) : (∑ r,f r)=f 0+f 1+f 2+f 3 := by
  simp [Fin.sum_univ_succ,add_assoc]

private theorem fin4_add_one (r : Fin 4) : r+1=![1,2,3,0] r := by fin_cases r <;> decide
private theorem fin4_add_two (r : Fin 4) : r+2=![2,3,0,1] r := by fin_cases r <;> decide
private theorem fin4_add_three (r : Fin 4) : r+3=![3,0,1,2] r := by fin_cases r <;> decide

theorem grouped_pair_sum {n : ℕ} (j : Fin n → Fin 4)
    (f : Fin 4 → Fin 4 → Fin n → Fin n → ℝ) :
    (∑ i,∑ l,f (j i) (j l) i l) =
      ∑ r,∑ s,∑ i ∈ quarterSet j r,∑ l ∈ quarterSet j s,f r s i l := by
  classical
  rw [← sum_quarter_sets j]
  apply Finset.sum_congr rfl
  intro r hr
  have hi (i : Fin n) : (∑ l,f (j i) (j l) i l)=
      ∑ s,∑ l ∈ quarterSet j s,f (j i) (j l) i l := (sum_quarter_sets j _).symm
  simp_rw [hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro l hl
  rw [(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hl).2]

theorem nonopposite_matrix_sum (M : Fin 4 → Fin 4 → ℝ)
    (hM : ∀ r s,M r s=M s r) :
    (∑ r,∑ s,if s=r+2 then 0 else M r s) = (∑ r,M r r)+2*∑ r,M r (r+1) := by
  simp only [fin4_sum]
  simp [fin4_add_one,fin4_add_two]
  rw [hM 1 0,hM 2 1,hM 3 2,hM 3 0]
  ring

theorem rawNonoppositeSum_eq_blocks {n : ℕ} (j : Fin n → Fin 4) (w a : Phase n) :
    rawNonoppositeSum j w a =
      (∑ r,∑ i ∈ quarterSet j r,∑ l ∈ quarterSet j r,w i*w l*numerator r r 0 (a i) (a l)) +
      2*∑ r,∑ i ∈ quarterSet j r,∑ l ∈ quarterSet j (r+1),
        w i*w l*numerator r (r+1) 0 (a i) (a l) := by
  classical
  let M := fun r s => ∑ i ∈ quarterSet j r,∑ l ∈ quarterSet j s,
    w i*w l*numerator r s 0 (a i) (a l)
  have hM (r s : Fin 4) : M r s=M s r := by
    dsimp [M]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    apply Finset.sum_congr rfl
    intro i hi
    rw [numerator_symm]
    ring
  have he : rawNonoppositeSum j w a = ∑ r,∑ s,if s=r+2 then 0 else M r s := by
    unfold rawNonoppositeSum
    rw [grouped_pair_sum j (fun r s i l => if s=r+2 then 0 else
      w i*w l*numerator r s 0 (a i) (a l))]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro s hs
    by_cases hop : s=r+2
    · simp [hop]
    · simp [hop,M]
  rw [he,nonopposite_matrix_sum M hM]

def sameMomentTerm (Y A B C : Fin 4 → ℝ) (r : Fin 4) : ℝ :=
  3*Y r*B r-3*(A r)^2+A r*C r-(B r)^2

def adjacentMomentTerm (Y A B C : Fin 4 → ℝ) (r : Fin 4) : ℝ :=
  -2*(B r*Y (r+1)+Y r*B (r+1)-2*A r*A (r+1))+
    C r*Y (r+1)-3*B r*A (r+1)+3*A r*B (r+1)-Y r*C (r+1)

theorem rawNonoppositeSum_eq_moments {n : ℕ} (j : Fin n → Fin 4) (w a : Phase n) :
    rawNonoppositeSum j w a =
      2*(∑ r,sameMomentTerm (fun s=>groupMoment j w a s 0) (fun s=>groupMoment j w a s 1)
        (fun s=>groupMoment j w a s 2) (fun s=>groupMoment j w a s 3) r)+
      2*(∑ r,adjacentMomentTerm (fun s=>groupMoment j w a s 0) (fun s=>groupMoment j w a s 1)
        (fun s=>groupMoment j w a s 2) (fun s=>groupMoment j w a s 3) r) := by
  rw [rawNonoppositeSum_eq_blocks]
  simp_rw [same_block_square_sum,adjacent_block_sum]
  simp only [groupMoment,sameMomentTerm,adjacentMomentTerm,← Finset.mul_sum]

theorem adjacentMomentSum_centered (Y A B C : Fin 4 → ℝ) (hcenter : (∑ r,A r)=0) :
    (∑ r,adjacentMomentTerm Y A B C r) =
      -2*(∑ r,B r*(Y (r+1)+Y (r+3)))-4*(A 0+A 2)^2+
      (∑ r,C r*(Y (r+1)-Y (r+3)))+3*(∑ r,A r*(B (r+1)-B (r+3))) := by
  have hc : A 0+A 1+A 2+A 3=0 := by simpa only [fin4_sum] using hcenter
  simp only [fin4_sum,adjacentMomentTerm]
  simp [fin4_add_one,fin4_add_three]
  have hp := congrArg (fun x : ℝ => 4*(A 0+A 2)*x) hc
  dsimp only at hp
  linear_combination hp

theorem neighbor_sum (B : Fin 4 → ℝ) :
    (∑ r : Fin 4,(B (r+1)+B (r+3)))=2*∑ r,B r := by
  simp only [fin4_sum]
  simp [fin4_add_one,fin4_add_three]
  ring

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.rawNonoppositeSum_eq_moments
#print axioms KuramotoCore.Round12.Projective.adjacentMomentSum_centered
