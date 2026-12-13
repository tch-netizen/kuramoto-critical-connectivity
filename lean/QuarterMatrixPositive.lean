import QuarterMatrixDual

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

theorem covariancePair_add (A B : Fin 2→Fin 2→ℝ)
    (X t z C : Fin 4→ℝ) (e : Fin 4) :
    covariancePair (fun i j => A i j+B i j) X t z C e=
      covariancePair A X t z C e+covariancePair B X t z C e := by
  unfold covariancePair
  ring

theorem covariancePair_gram_nonneg {k : ℕ} (G : Fin 2→Fin k→ℝ)
    (X t z C : Fin 4→ℝ) (e : Fin 4)
    (hp : ∀ y,0≤covarianceQuad X t z C e y) :
    0≤covariancePair (gramMatrix G) X t z C e := by
  rw [covariancePair_gram]
  exact Finset.sum_nonneg (fun a _ => hp _)

theorem responsePair_gram_nonneg {k : ℕ} (G : Fin 5→Fin k→ℝ)
    (X t v : Fin 4→ℝ) (ω : ℝ) (hp : ∀ y,0≤responseQuad X t v ω y) :
    0≤responsePair (gramMatrix G) X t v ω := by
  rw [responsePair_gram]
  exact Finset.sum_nonneg (fun a _ => hp _)

theorem covariancePair_rankOne_nonneg (a : ℝ) (u : Fin 2→ℝ)
    (X t z C : Fin 4→ℝ) (e : Fin 4) (ha : 0≤a)
    (hp : ∀ y,0≤covarianceQuad X t z C e y) :
    0≤covariancePair (rankOneMatrix a u) X t z C e := by
  rw [covariancePair_rankOne]
  exact mul_nonneg ha (hp u)

theorem covariancePair_rankTwo_nonneg (a b c : ℝ) (u v : Fin 2→ℝ)
    (X t z C : Fin 4→ℝ) (e : Fin 4) (ha : 0<a) (hd : 0≤a*c-b^2)
    (hp : ∀ y,0≤covarianceQuad X t z C e y) :
    0≤covariancePair (rankTwoMatrix a b c u v) X t z C e := by
  rw [covariancePair_rankTwo a b c u v X t z C e ha.ne']
  exact add_nonneg (mul_nonneg ha.le (hp _)) (mul_nonneg (div_nonneg hd ha.le) (hp v))

theorem responsePair_rankTwo_nonneg (a b c : ℝ) (u v : Fin 5→ℝ)
    (X t w : Fin 4→ℝ) (ω : ℝ) (ha : 0<a) (hd : 0≤a*c-b^2)
    (hp : ∀ y,0≤responseQuad X t w ω y) :
    0≤responsePair (rankTwoMatrix a b c u v) X t w ω := by
  rw [responsePair_rankTwo a b c u v X t w ω ha.ne']
  exact add_nonneg (mul_nonneg ha.le (hp _)) (mul_nonneg (div_nonneg hd ha.le) (hp v))

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.covariancePair_add
#print axioms KuramotoCore.QuarterKernel.covariancePair_gram_nonneg
#print axioms KuramotoCore.QuarterKernel.responsePair_gram_nonneg
#print axioms KuramotoCore.QuarterKernel.covariancePair_rankOne_nonneg
#print axioms KuramotoCore.QuarterKernel.covariancePair_rankTwo_nonneg
#print axioms KuramotoCore.QuarterKernel.responsePair_rankTwo_nonneg
