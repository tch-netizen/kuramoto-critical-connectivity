import PhysicalDualEnvelope
import ProjectiveMomentDefs

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.PhysicalDual

def jointTrialMatrix {n m : ℕ} (G : Graph n) (θ : Phase n)
    (F : Fin m → Phase n) : Matrix (Fin m) (Fin m) ℝ :=
  fun k l => ∑ i,∑ j,Projective.closedEdge G i j*Real.cos (θ i-θ j)*
    (F k i-F k j)*(F l i-F l j)

theorem sum_swap_four {m n : ℕ} (f : Fin m → Fin m → Fin n → Fin n → ℝ) :
    (∑ k,∑ l,∑ i,∑ j,f k l i j)=(∑ i,∑ j,∑ k,∑ l,f k l i j) := by
  calc
    _ = ∑ k,∑ i,∑ j,∑ l,f k l i j := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]

theorem jointTrialMatrix_quadratic {n m : ℕ} (G : Graph n) (θ : Phase n)
    (F : Fin m → Phase n) (z : Fin m → ℝ) :
    dotProduct (star z) (Matrix.mulVec (jointTrialMatrix G θ F) z)=
      2*hessianForm G θ (fun i=>∑ k,z k*F k i) := by
  have he : dotProduct (star z) (Matrix.mulVec (jointTrialMatrix G θ F) z)=
      ∑ i,∑ j,Projective.closedEdge G i j*Real.cos (θ i-θ j)*
        ((∑ k,z k*F k i)-(∑ k,z k*F k j))^2 := by
    simp only [jointTrialMatrix,Matrix.mulVec,dotProduct,Pi.star_apply,star_trivial,
      Finset.mul_sum,Finset.sum_mul]
    rw [sum_swap_four]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have hs : (∑ k,z k*F k i)-(∑ k,z k*F k j)=∑ k,z k*(F k i-F k j) := by
      simp only [mul_sub,Finset.sum_sub_distrib]
    rw [hs,pow_two]
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [he]
  simpa only [mul_assoc] using closed_trial_sum G θ (fun i=>∑ k,z k*F k i)

/-- Full cross terms are retained: this is stronger than testing each basis
function separately. The basis may depend on the actual phases. -/
theorem localMinimum_jointTrialMatrix_posSemidef {n m : ℕ} (G : Graph n)
    {θ : Phase n} (h : IsLocalMinimum G θ) (F : Fin m → Phase n) :
    (jointTrialMatrix G θ F).PosSemidef := by
  constructor
  · ext k l
    simp only [Matrix.conjTranspose_apply,star_trivial,jointTrialMatrix]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  · intro z
    rw [jointTrialMatrix_quadratic]
    exact mul_nonneg (by norm_num) (localMinimum_hessian_nonneg G h _)

end KuramotoCore.Round12.PhysicalDual

end

#print axioms KuramotoCore.Round12.PhysicalDual.jointTrialMatrix_quadratic
#print axioms KuramotoCore.Round12.PhysicalDual.localMinimum_jointTrialMatrix_posSemidef
