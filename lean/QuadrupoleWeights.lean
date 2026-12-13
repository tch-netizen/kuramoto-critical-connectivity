import PhaseBinQuotient
import UpperOrderBounds
import PrincipalHarmonicDirection

noncomputable section

namespace KuramotoCore.Round12.Quadrupole

open Projective PhysicalDual

variable {n : ℕ}

/-- Add only diagonal weight to the missing pairs to give every row mass q. -/
def padded (G : Graph n) (q : ℝ) (i j : Fin n) : ℝ :=
  1-closedEdge G i j+(if i=j then q-missingCount G i else 0)

theorem padded_nonneg (G : Graph n) (q : ℝ)
    (hmiss : ∀i,missingCount G i≤q) (i j : Fin n) : 0≤padded G q i j := by
  apply add_nonneg (sub_nonneg.mpr (closedEdge_le_one G i j))
  split_ifs
  · exact sub_nonneg.mpr (hmiss i)
  · exact le_rfl

theorem padded_symm (G : Graph n) (q : ℝ) (i j : Fin n) :
    padded G q i j=padded G q j i := by
  by_cases h : i=j
  · subst j
    rfl
  · simp only [padded,if_neg h,if_neg (Ne.symm h),closedEdge_symm G i j]

theorem padded_row (G : Graph n) (q : ℝ) (i : Fin n) :
    (∑j,padded G q i j)=q := by
  classical
  have hd := degree_add_missingCount G i
  simp only [padded,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    sum_closedEdge_eq_degree,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  linarith only [hd]

theorem padded_left (G : Graph n) (q : ℝ) (v : Phase n) :
    (∑i,∑j,padded G q i j*v i)=q*∑i,v i := by
  simp only [← Finset.sum_mul,padded_row,← Finset.mul_sum]

theorem padded_right (G : Graph n) (q : ℝ) (v : Phase n) :
    (∑i,∑j,padded G q i j*v j)=q*∑i,v i := by
  rw [Finset.sum_comm,← padded_left G q v]
  apply Finset.sum_congr rfl
  intro j _hj
  apply Finset.sum_congr rfl
  intro i _hi
  rw [padded_symm G q i j]

theorem padded_sin_row (G : Graph n) (q : ℝ) {θ : Phase n}
    (h : IsLocalMinimum G θ) (i : Fin n) :
    (∑j,padded G q i j*Real.sin (θ i-θ j))=sinProjection θ i := by
  have hdiag (j : Fin n) :
      (if i=j then q-missingCount G i else 0)*Real.sin (θ i-θ j)=0 := by
    by_cases h' : i=j
    · subst j
      simp
    · rw [if_neg h',zero_mul]
  simp only [padded,add_mul,hdiag,add_zero,sub_mul,one_mul,Finset.sum_sub_distrib,
    localMinimum_closed_row_force G h i,sub_zero,sum_sin_sub]

def torqueCost (G : Graph n) (q : ℝ) (θ : Phase n) : ℝ :=
  ∑i,∑j,padded G q i j*Real.sin (θ i-θ j)^2

theorem padded_torque (G : Graph n) (q : ℝ) (hq : 0<q)
    (hmiss : ∀i,missingCount G i≤q) {θ : Phase n} (h : IsLocalMinimum G θ) :
    (∑i,sinProjection θ i^2)≤q*torqueCost G q θ := by
  unfold torqueCost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _hi
  let a := sinProjection θ i
  have hs : 0 ≤ ∑j,padded G q i j*(q*Real.sin (θ i-θ j)-a)^2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (padded_nonneg G q hmiss i j) (sq_nonneg _)
  have he (j : Fin n) :
      padded G q i j*(q*Real.sin (θ i-θ j)-a)^2 =
        q^2*(padded G q i j*Real.sin (θ i-θ j)^2)-
        (2*q*a)*(padded G q i j*Real.sin (θ i-θ j))+a^2*padded G q i j := by ring
  simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    padded_sin_row G q h,padded_row] at hs
  apply (mul_le_mul_left hq).mp
  dsimp [a] at hs
  linarith only [hs]

end KuramotoCore.Round12.Quadrupole
end

#print axioms KuramotoCore.Round12.Quadrupole.padded_torque
