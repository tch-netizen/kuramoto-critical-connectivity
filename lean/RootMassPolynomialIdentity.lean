import RootMassPolynomial

open scoped BigOperators
namespace KuramotoCore.QuarterKernel

theorem coefficientPolynomial_linear_combination (f : Fin 4→Fin 10→ℝ)
    (η r : Fin 4→ℝ) :
    (∑ e,η e*coefficientPolynomial (f e) r)=
      ∑ m,(∑ e,η e*f e m)*monomials r m := by
  simp only [coefficientPolynomial,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem polynomial_identity_of_coefficients (p : Fin 10→ℝ)
    (f : Fin 4→Fin 10→ℝ) (η r : Fin 4→ℝ) (G N : Fin 4→Fin 4→ℝ)
    (h : ∀ m,p m+(∑ e,η e*f e m)+matrixCoefficients (gramMatrix G) m+
      matrixCoefficients N m=0) :
    coefficientPolynomial p r+(∑ e,η e*coefficientPolynomial (f e) r)+
      gramPolynomial G r+nonnegativePolynomial N r=0 := by
  rw [coefficientPolynomial_linear_combination,
    ←coefficientPolynomial_gram,←coefficientPolynomial_nonnegative]
  unfold coefficientPolynomial
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro m _
  rw [←add_mul,←add_mul,←add_mul,h m,zero_mul]

end KuramotoCore.QuarterKernel
#print axioms KuramotoCore.QuarterKernel.coefficientPolynomial_linear_combination
#print axioms KuramotoCore.QuarterKernel.polynomial_identity_of_coefficients
