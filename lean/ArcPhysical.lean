import ArcIntegral

noncomputable section
namespace KuramotoCore.Round12.Arc

theorem label_CS (i : Fin 4) : C i^2+S i^2=1 := by
  fin_cases i <;> norm_num [C,S]

theorem C_diff (i j : Fin 4) : C (j-i)=C i*C j+S i*S j := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sub_def,C,S]
  all_goals rfl

theorem S_diff (i j : Fin 4) : S (j-i)=C i*S j-S i*C j := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sub_def,C,S]
  all_goals rfl

def testX (P : Point) := C P.i*P.fx-S P.i*P.fy
def testY (P : Point) := S P.i*P.fx+C P.i*P.fy

theorem jump_square (P Q : Point) :
    jump P Q=(testX P-testX Q)^2+(testY P-testY Q)^2 := by
  have h (x y : ℝ) :
      (C P.i*x+S P.i*y)^2+(-S P.i*x+C P.i*y)^2=x^2+y^2 := by
    linear_combination (x^2+y^2)*label_CS P.i
  rw [←h]
  unfold jump testX testY
  rw [C_diff,S_diff]
  congr 2
  · linear_combination -P.fx*label_CS P.i
  · linear_combination -P.fy*label_CS P.i

theorem cos_pair (P Q : Point) :
    FCos 0 P*FCos 0 Q+FSin 0 P*FSin 0 Q =
      C (Q.i-P.i)*(P.u*Q.u+P.x*Q.x)+S (Q.i-P.i)*(P.x*Q.u-P.u*Q.x) := by
  simp only [FCos,FSin,sub_zero]
  rw [C_diff,S_diff]
  ring

theorem sin_pair (P Q : Point) :
    FSin 0 P*FCos 0 Q-FCos 0 P*FSin 0 Q =
      C (Q.i-P.i)*(P.x*Q.u-P.u*Q.x)-S (Q.i-P.i)*(P.u*Q.u+P.x*Q.x) := by
  simp only [FCos,FSin,sub_zero]
  rw [C_diff,S_diff]
  ring

open PhysicalDual
variable {n : ℕ}

def trials (P : Fin n → Point) : Fin 2 → Phase n :=
  ![fun i=>testX (P i),fun i=>testY (P i)]

theorem charged_kernel (θ : Phase n) (P : Fin n → Point) (α : ℝ)
    (hθ : ∀i,Real.cos (θ i-α)=FCos 0 (P i) ∧ Real.sin (θ i-α)=FSin 0 (P i))
    (i j : Fin n) :
    kernel θ (fun k=>(P k).price) (fun k=>(P k).H) (trials P) i j =
      charged (P i) (P j) := by
  unfold kernel
  rw [Fin.sum_univ_two]
  change (P i).price+(P j).price+((P i).H-(P j).H)*Real.sin (θ i-θ j)+
    (Real.cos (θ i-θ j)*(testX (P i)-testX (P j))^2+
    Real.cos (θ i-θ j)*(testY (P i)-testY (P j))^2)=_
  rw [←mul_add,←jump_square,show θ i-θ j=(θ i-α)-(θ j-α) by ring,
    Real.sin_sub (θ i-α) (θ j-α),Real.cos_sub (θ i-α) (θ j-α),
    (hθ i).1,(hθ i).2,(hθ j).1,(hθ j).2,cos_pair,sin_pair]
  unfold charged K
  ring

def clip (μ : ℝ) (P Q : Point) := max (charged P Q) 0-μ*(P.price+Q.price)

theorem physical_nonneg (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (μ : ℝ) (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (P : Fin n → Point) (hP : ∀i,(P i).Valid) (α : ℝ)
    (hθ : ∀i,Real.cos (θ i-α)=FCos 0 (P i) ∧ Real.sin (θ i-α)=FSin 0 (P i)) :
    0≤measure (fun i=>measure (fun j=>clip μ (P i) (P j))) := by
  classical
  have hm (i : Fin n) : μ*(n:ℝ)≤(G.degree i:ℝ)+1 := by
    have hh : minimumDegree G≤G.degree i := G.minDegree_le_degree i
    exact hd.trans (add_le_add_right (by exact_mod_cast hh : (minimumDegree G:ℝ)≤(G.degree i:ℝ)) 1)
  have hp (i : Fin n) : 0≤(P i).price :=
    mul_nonneg (by norm_num [p]) (mul_nonneg (hP i).pos.le (sq_nonneg _))
  have hu := localMinimum_clipped_kernel G h (fun i=>(P i).price) (fun i=>(P i).H)
    (trials P) (μ*(n:ℝ)) hp hm
  simp_rw [charged_kernel θ P α hθ] at hu
  apply meas_pair_bound
  simp only [clip,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [hu]

end KuramotoCore.Round12.Arc
end

#print axioms KuramotoCore.Round12.Arc.physical_nonneg
