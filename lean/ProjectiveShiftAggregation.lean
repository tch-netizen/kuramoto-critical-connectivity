import ProjectiveGroupExpansion

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.Projective

open ProjectiveMoments

theorem opposite_iff (r s : Fin 4) : r=s+2 ↔ s=r+2 := by
  fin_cases r <;> fin_cases s <;> decide

theorem nonopposite_row_constant {n : ℕ} (j : Fin n → Fin 4) (r : Fin 4) (t : ℝ) :
    (∑ l,if j l=r+2 then 0 else t) =
      ((n : ℝ)-((quarterSet j (r+2)).card : ℝ))*t := by
  have hterm (l : Fin n) : (if j l=r+2 then (0 : ℝ) else t) =
      t-(if j l=r+2 then t else 0) := by split_ifs <;> ring
  simp_rw [hterm,Finset.sum_sub_distrib]
  have hh : (∑ l,if j l=r+2 then t else 0) = ((quarterSet j (r+2)).card : ℝ)*t := by
    simp [quarterSet,Finset.sum_ite]
  rw [hh]
  simp
  ring

theorem nonoppositeShiftedSum_eq {n : ℕ} (j : Fin n → Fin 4) (w a : Phase n) :
    nonoppositeShiftedSum j w a = rawNonoppositeSum j w a+
      10*∑ i,w i*(a i)^2*((n : ℝ)-((quarterSet j (j i+2)).card : ℝ)) := by
  have hterm (i l : Fin n) :
      (if j l=j i+2 then 0 else shiftedPair (j i) (j l) (w i) (w l) (a i) (a l)) =
      (if j l=j i+2 then 0 else w i*w l*numerator (j i) (j l) 0 (a i) (a l))+
      (if j l=j i+2 then 0 else 5*w i*(a i)^2)+
      (if j l=j i+2 then 0 else 5*w l*(a l)^2) := by
    unfold shiftedPair
    split_ifs <;> ring
  unfold nonoppositeShiftedSum
  simp_rw [hterm,Finset.sum_add_distrib]
  have hswap : (∑ i,∑ l,if j l=j i+2 then 0 else 5*w l*(a l)^2) =
      (∑ i,∑ l,if j l=j i+2 then 0 else 5*w i*(a i)^2) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro l hl
    by_cases hji : j i=j l+2
    · have hij := (opposite_iff (j i) (j l)).1 hji
      simp only [if_pos hji,if_pos hij]
    · have hij : ¬j l=j i+2 := fun hh => hji ((opposite_iff (j i) (j l)).2 hh)
      simp only [if_neg hji,if_neg hij]
  rw [hswap]
  simp_rw [nonopposite_row_constant]
  change rawNonoppositeSum j w a+_+_=rawNonoppositeSum j w a+_
  have he : (∑ i,((n : ℝ)-((quarterSet j (j i+2)).card : ℝ))*(5*w i*(a i)^2)) =
      5*(∑ i,w i*(a i)^2*((n : ℝ)-((quarterSet j (j i+2)).card : ℝ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he]
  ring

theorem nonoppositeShiftedSum_upper {n : ℕ} (j : Fin n → Fin 4) (w a : Phase n)
    (xlo : ℝ) (hw : ∀ i,0≤w i)
    (hX : ∀ r,xlo≤((quarterSet j r).card : ℝ)) :
    nonoppositeShiftedSum j w a ≤ rawNonoppositeSum j w a+
      10*((n : ℝ)-xlo)*(∑ i,w i*(a i)^2) := by
  rw [nonoppositeShiftedSum_eq]
  have hh : (∑ i,w i*(a i)^2*((n : ℝ)-((quarterSet j (j i+2)).card : ℝ))) ≤
      ((n : ℝ)-xlo)*(∑ i,w i*(a i)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hp := mul_le_mul_of_nonneg_left
      (show (n : ℝ)-((quarterSet j (j i+2)).card : ℝ)≤(n : ℝ)-xlo by linarith only [hX (j i+2)])
      (mul_nonneg (hw i) (sq_nonneg (a i)))
    nlinarith only [hp]
  linarith only [hh]

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.nonoppositeShiftedSum_upper
