import WeakShiftVertex

open scoped BigOperators
namespace KuramotoCore.QuarterKernel
open Round12.TinyTrial

theorem weakShift_transfer {n : ℕ} (hn : 0<n)
    (B R : Finset (Fin n)) (j : Fin n→Fin 4) (hRB : R⊆B)
    (hbad : ((outside R).card:ℝ)≤3*weakShiftRadius*(n:ℝ))
    (s : Fin 3)
    (hshape : ∀i,|((group R j i).card:ℝ)/(R.card:ℝ)-RootMassGeometry.massVertices s 2 i|≤
      200*(48004*weakShiftRadius)+Real.sqrt (6000*(2*weakShiftTolerance+
        112*weakShiftBound*(200*(48004*weakShiftRadius))))) :
    ∀i,|((group B j i).card:ℝ)/((B.card:ℝ)/(3+criticalD))-
      (if i=weakShiftSmall s then criticalD else 1)|≤1/10^30 := by
  intro i
  have h1 := weakShift_fraction hn B R j hRB hbad i
  have h2 := (hshape i).trans weakShiftRadius_error
  have h3 := (abs_sub_le _ _ _).trans (add_le_add h1 h2)
  rw [weakShift_vertex] at h3
  let a := if i=weakShiftSmall s then criticalD else 1
  have hd : 0<3+criticalD := by linarith only [critical_ranges.1]
  have hu : 3+criticalD≤4 := by linarith only [critical_ranges.2.1]
  have he (x y : ℝ) : x/(y/(3+criticalD))-a=(x/y-a/(3+criticalD))*(3+criticalD) := by
    rw [sub_mul,div_mul_cancel₀ _ (ne_of_gt hd),div_div_eq_mul_div]
    ring
  rw [he,abs_mul,abs_of_pos hd]
  have h4 := mul_le_mul h3 hu hd.le (by have := weakShiftRadius_pos; positivity)
  exact h4.trans (by linarith only [weakShiftRadius_tiny])

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.weakShift_transfer
