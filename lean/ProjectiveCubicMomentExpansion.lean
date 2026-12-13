import ProjectiveGroupExpansion

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.Projective

open ProjectiveMoments

theorem same_cubic_block_sum {n : ℕ} (S T : Finset (Fin n)) (w a : Phase n) (j : Fin 4) (k : ℝ) :
    (∑ i ∈ S,∑ l ∈ T,w i*w l*(numerator j j k (a i) (a l)-numerator j j 0 (a i) (a l))) =
      k*(moment S w a 4*moment T w a 0+moment S w a 0*moment T w a 4-
        moment S w a 3*moment T w a 1-moment S w a 1*moment T w a 3) := by
  simp_rw [same_numerator]
  unfold moment
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  simp_rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem adjacent_cubic_block_sum {n : ℕ} (S T : Finset (Fin n)) (w a : Phase n) (j : Fin 4) (k : ℝ) :
    (∑ i ∈ S,∑ l ∈ T,w i*w l*(numerator j (j+1) k (a i) (a l)-numerator j (j+1) 0 (a i) (a l))) =
      k*(-moment S w a 3*moment T w a 0+moment S w a 0*moment T w a 3-
        moment S w a 4*moment T w a 1+moment S w a 1*moment T w a 4) := by
  simp_rw [adjacent_numerator]
  unfold moment
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  simp_rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  ring

def cubicMomentCorrection (Y A C D : Fin 4 → ℝ) : ℝ :=
  ∑ r,(Y r*D r-A r*C r-C r*(Y (r+1)-Y (r+3))+A r*(D (r+1)-D (r+3)))

theorem cubic_cyclic_identity (Y A C D : Fin 4 → ℝ) :
    (∑ r,(Y r*D r-A r*C r))+
      (∑ r,(-C r*Y (r+1)+Y r*C (r+1)-D r*A (r+1)+A r*D (r+1))) =
      cubicMomentCorrection Y A C D := by
  have h1 (r : Fin 4) : r+1=![1,2,3,0] r := by fin_cases r <;> decide
  have h3 (r : Fin 4) : r+3=![3,0,1,2] r := by fin_cases r <;> decide
  unfold cubicMomentCorrection
  simp only [fin4_sum]
  simp [h1,h3]
  ring

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.same_cubic_block_sum
#print axioms KuramotoCore.Round12.Projective.adjacent_cubic_block_sum
#print axioms KuramotoCore.Round12.Projective.cubic_cyclic_identity

