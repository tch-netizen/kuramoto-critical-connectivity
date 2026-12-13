import QuarterGlobalCertificate

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

theorem linearSlope_baryField (β γ : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ)
    (X L U : Fin 4 → Fin 4 → ℝ) (r : Fin 4 → ℝ) (i : Fin 4) :
    linearSlope (fun _ => 0) β γ H (baryField X r) (baryField L r) (baryField U r) i=
      ∑ u,r u*linearSlope (fun _ => 0) β γ H (X u) (L u) (U u) i := by
  simp only [linearSlope,baryField,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
  ring

theorem barycentric_coefficient_expansion (β γ : Fin 4 → Fin 4 → ℝ)
    (H : Fin 4 → Fin 4 → Fin 4 → ℝ) (X L U : Fin 4 → Fin 4 → ℝ)
    (scale r : Fin 4 → ℝ) (i : Fin 4) :
    (∑ v,r v*linearSlope (fun _ => 0) (β v) (γ v) (H v)
      (baryField X r) (baryField L r) (baryField U r) i)+
      (∑ v,r v*scale v)*(baryField X r i)=
    ∑ v,∑ u,r v*r u*(linearSlope (fun _ => 0) (β v) (γ v) (H v) (X u) (L u) (U u) i+
      scale v*X u i) := by
  have hp : (∑ v,r v*scale v)*(baryField X r i)=
      ∑ v,∑ u,r v*r u*(scale v*X u i) := by
    unfold baryField
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _hv
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _hu
    ring
  simp_rw [linearSlope_baryField]
  rw [hp]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _hv
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _hu
  ring

theorem quadratic_upper_triangle (C : Fin 4 → Fin 4 → ℝ) (r : Fin 4 → ℝ) :
    (∑ v,∑ u,r v*r u*C v u)=
      (∑ v,(r v)^2*C v v)+
      r 0*r 1*(C 0 1+C 1 0)+r 0*r 2*(C 0 2+C 2 0)+r 0*r 3*(C 0 3+C 3 0)+
      r 1*r 2*(C 1 2+C 2 1)+r 1*r 3*(C 1 3+C 3 1)+r 2*r 3*(C 2 3+C 3 2) := by
  norm_num [Fin.sum_univ_succ]
  simp only [show (2 : Fin 3).succ=(3 : Fin 4) from rfl]
  ring

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.linearSlope_baryField
#print axioms KuramotoCore.QuarterKernel.barycentric_coefficient_expansion
#print axioms KuramotoCore.QuarterKernel.quadratic_upper_triangle
