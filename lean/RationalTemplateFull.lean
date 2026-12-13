import RationalTemplateWitness
import RationalTemplateDiagonal

open scoped BigOperators

namespace KuramotoCore.RationalTemplate

/-- Full diagonal-one template API: diagonal entries represent the clique fibers. -/
theorem nonsynchronousLocalMinimumExists_of_rational_full_template {n : ℕ}
    (x : Fin n → ℚ) (P : Fin n → Fin n → ℚ) (θ : Phase n)
    (hx : ∀ i,0<x i) (hsum : ∑ i,x i=1)
    (hP0 : ∀ i j,0≤P i j) (hP1 : ∀ i j,P i j≤1)
    (hsym : ∀ i j,P i j=P j i) (hdiag : ∀ i,P i i=1)
    (hstat : ∀ i,(∑ j,(P i j:ℝ)*(x j:ℝ)*Real.sin (θ i-θ j))=0)
    (i0 : Fin n)
    (hpos : ∀ y : Phase n,y i0=0 → 0<(∑ i,(y i)^2) →
      0<quotient (fun i => (x i:ℝ)) (fun i j => (P i j:ℝ)) θ y)
    (hcoef : ∀ i,0<coefficient (fun i => (x i:ℝ)) (fun i j => (P i j:ℝ)) θ i)
    (hns : ¬Synchronous θ) (τ : ℝ)
    (hτ : ∀ i,τ<∑ j,(P i j:ℝ)*(x j:ℝ)) :
    NonsynchronousLocalMinimumExists τ := by
  apply nonsynchronousLocalMinimumExists_of_rational_template x (crossDensity P) θ
    hx hsum (crossDensity_nonneg P hP0) (crossDensity_le_one P hP1)
    (crossDensity_symm P hsym) (crossDensity_diag P) ?_ i0 ?_ ?_ hns τ ?_
  · intro i
    rw [cross_stationarity]
    exact hstat i
  · intro y hy hn
    rw [cross_quotient]
    exact hpos y hy hn
  · intro i
    rw [cross_coefficient]
    exact hcoef i
  · intro i
    rw [cross_degree x P hdiag]
    exact hτ i

end KuramotoCore.RationalTemplate

#print axioms KuramotoCore.RationalTemplate.nonsynchronousLocalMinimumExists_of_rational_full_template
