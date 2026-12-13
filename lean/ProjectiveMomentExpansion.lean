import ProjectiveMomentDefs
import ProjectiveTrial

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.Projective

open ProjectiveMoments

theorem same_block_sum {n : ℕ} (S T : Finset (Fin n)) (w a : Phase n) (j : Fin 4) :
    (∑ i ∈ S, ∑ l ∈ T, w i*w l*numerator j j 0 (a i) (a l)) =
      3*(moment S w a 2*moment T w a 0+moment S w a 0*moment T w a 2-
        2*moment S w a 1*moment T w a 1)+
      moment S w a 3*moment T w a 1+moment S w a 1*moment T w a 3-
        2*moment S w a 2*moment T w a 2 := by
  simp_rw [same_numerator]
  unfold moment
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  simp_rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem adjacent_block_sum {n : ℕ} (S T : Finset (Fin n)) (w a : Phase n) (j : Fin 4) :
    (∑ i ∈ S, ∑ l ∈ T, w i*w l*numerator j (j+1) 0 (a i) (a l)) =
      -2*(moment S w a 2*moment T w a 0+moment S w a 0*moment T w a 2-
        2*moment S w a 1*moment T w a 1)+
      moment S w a 3*moment T w a 0-3*moment S w a 2*moment T w a 1+
        3*moment S w a 1*moment T w a 2-moment S w a 0*moment T w a 3 := by
  simp_rw [adjacent_numerator]
  unfold moment
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  simp_rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem same_block_square_sum {n : ℕ} (S : Finset (Fin n)) (w a : Phase n) (j : Fin 4) :
    (∑ i ∈ S, ∑ l ∈ S, w i*w l*numerator j j 0 (a i) (a l)) =
      2*(3*moment S w a 0*moment S w a 2-3*(moment S w a 1)^2+
        moment S w a 1*moment S w a 3-(moment S w a 2)^2) := by
  rw [same_block_sum]
  ring

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.same_block_sum
#print axioms KuramotoCore.Round12.Projective.adjacent_block_sum
