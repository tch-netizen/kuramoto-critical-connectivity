import QuarterBudgetAbsorption

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

theorem affine_arrow_homogenize (S T V : Fin 4 → ℝ) (E α : ℝ)
    (hα : 0≤α) (hdiag : ∀ i,0≤S i*T i)
    (h : ∀ r : Fin 4 → ℝ,0≤α*E+2*(∑ i,V i*r i)+α*(∑ i,S i*T i*(r i)^2)) :
    ∀ y : Fin 5 → ℝ,0≤α*E*(y 0)^2+
      2*y 0*(∑ i,V i*y i.succ)+α*(∑ i,S i*T i*(y i.succ)^2) := by
  intro y
  by_cases hy : y 0=0
  · simp only [hy,zero_pow (by decide : 2≠0),mul_zero,zero_mul,zero_add]
    exact mul_nonneg hα (Finset.sum_nonneg (fun i _ => mul_nonneg (hdiag i) (sq_nonneg _)))
  · have hh := h (fun i => y i.succ/y 0)
    have h1 : (∑ i,V i*(y i.succ/y 0))=(∑ i,V i*y i.succ)/y 0 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    have h2 : (∑ i,S i*T i*(y i.succ/y 0)^2)=(∑ i,S i*T i*(y i.succ)^2)/(y 0)^2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _hi
      rw [div_pow]
      ring
    rw [h1,h2] at hh
    have hm := mul_nonneg hh (sq_nonneg (y 0))
    have he : (α*E+2*((∑ i,V i*y i.succ)/y 0)+α*((∑ i,S i*T i*(y i.succ)^2)/(y 0)^2))*(y 0)^2=
        α*E*(y 0)^2+2*y 0*(∑ i,V i*y i.succ)+α*(∑ i,S i*T i*(y i.succ)^2) := by
      field_simp [hy]
      ring
    rw [he] at hm
    exact hm

theorem affine_arrow_rescale (S T V : Fin 4 → ℝ) (E α : ℝ)
    (hα : 0<α) (hdiag : ∀ i,0≤S i*T i)
    (h : ∀ r : Fin 4 → ℝ,0≤α*E+2*(∑ i,V i*r i)+α*(∑ i,S i*T i*(r i)^2)) :
    ∀ y : Fin 5 → ℝ,0≤α^2*E*(y 0)^2+
      2*y 0*(∑ i,V i*y i.succ)+∑ i,S i*T i*(y i.succ)^2 :=
  arrow_rescale S T V E α hα (affine_arrow_homogenize S T V E α hα.le hdiag h)

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.affine_arrow_rescale
