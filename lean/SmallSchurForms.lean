import SmallSchurAxes

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc

def weightedForm (u : Fin 3 → ℝ) (x y : Fin 3 → Four) (i j : Fin 4) :=
  ∑k,u k*x k i*y k j

theorem weighted_bil (u : Fin 3 → ℝ) (x y : Fin 3 → Four) (s z : Four) :
    bil (weightedForm u x y) s z=∑k,u k*dotProduct (x k) s*dotProduct (y k) z := by
  simp only [bil,weightedForm,dotProduct,Finset.mul_sum,Finset.sum_mul]
  have hi (i : Fin 4) :
      (∑j,∑k,s i*(u k*x k i*y k j)*z j)=∑k,∑j,s i*(u k*x k i*y k j)*z j :=
    Finset.sum_comm
  simp_rw [hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem bil_shift (M : Rates) (g : ℝ) (s : Four) :
    bil (fun i j=>M i j-g) s s=bil M s s-g*(∑i,s i)^2 := by
  simp only [bil,mul_sub,sub_mul,Finset.sum_sub_distrib,pow_two]
  congr 1
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bil_linear (q s z : Four) :
    bil (fun i j=>q j-if i=j then 1 else 0) s z=
      (∑i,s i)*dotProduct q z-dotProduct s z := by
  simp only [bil,mul_sub,sub_mul,Finset.sum_sub_distrib,dotProduct]
  simp [Finset.sum_mul,Finset.mul_sum,mul_ite,ite_mul,mul_assoc]
  exact Finset.sum_comm

theorem bil_minus (M : Rates) (s : Four) :
    bil (fun i j=>M i j-if i=j then 4/100 else 0) s s=
      bil M s s-4/100*sumSq s := by
  simp only [bil,mul_sub,sub_mul,Finset.sum_sub_distrib]
  simp only [mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  unfold sumSq
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.weighted_bil
#print axioms KuramotoCore.Round12.SmallArc.bil_minus
