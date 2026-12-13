import QuarterBarycentricExpansion
import QuarterMatrixPositive

open scoped BigOperators
namespace KuramotoCore.QuarterKernel

def monomials (r : Fin 4→ℝ) : Fin 10→ℝ :=
  ![r 0*r 0,r 0*r 1,r 0*r 2,r 0*r 3,r 1*r 1,r 1*r 2,r 1*r 3,
    r 2*r 2,r 2*r 3,r 3*r 3]

def coefficientPolynomial (c : Fin 10→ℝ) (r : Fin 4→ℝ) : ℝ :=
  ∑ m,c m*monomials r m

def matrixCoefficients (C : Fin 4→Fin 4→ℝ) : Fin 10→ℝ :=
  ![C 0 0,C 0 1+C 1 0,C 0 2+C 2 0,C 0 3+C 3 0,C 1 1,
    C 1 2+C 2 1,C 1 3+C 3 1,C 2 2,C 2 3+C 3 2,C 3 3]

theorem coefficientPolynomial_matrix (C : Fin 4→Fin 4→ℝ) (r : Fin 4→ℝ) :
    coefficientPolynomial (matrixCoefficients C) r=∑ v,∑ u,r v*r u*C v u := by
  norm_num [coefficientPolynomial,matrixCoefficients,monomials,Fin.sum_univ_succ]
  simp [Fin.succ]
  ring

theorem coefficientPolynomial_product (A B r : Fin 4→ℝ) :
    coefficientPolynomial (matrixCoefficients (fun v u => A v*B u)) r=
      (∑ v,r v*A v)*(∑ u,r u*B u) := by
  rw [coefficientPolynomial_matrix]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  ring

theorem coefficientPolynomial_gram (G : Fin 4→Fin 4→ℝ) (r : Fin 4→ℝ) :
    coefficientPolynomial (matrixCoefficients (gramMatrix G)) r=gramPolynomial G r := by
  rw [coefficientPolynomial_matrix]
  norm_num [gramMatrix,gramPolynomial,Fin.sum_univ_succ]
  simp [Fin.succ]
  ring

theorem coefficientPolynomial_nonnegative (N : Fin 4→Fin 4→ℝ) (r : Fin 4→ℝ) :
    coefficientPolynomial (matrixCoefficients N) r=nonnegativePolynomial N r := by
  rw [coefficientPolynomial_matrix]
  unfold nonnegativePolynomial
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  ring

end KuramotoCore.QuarterKernel
#print axioms KuramotoCore.QuarterKernel.coefficientPolynomial_matrix
#print axioms KuramotoCore.QuarterKernel.coefficientPolynomial_product
#print axioms KuramotoCore.QuarterKernel.coefficientPolynomial_gram
#print axioms KuramotoCore.QuarterKernel.coefficientPolynomial_nonnegative
