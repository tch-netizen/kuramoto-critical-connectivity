import QuarterSoftModes
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthonormal

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

/-- Finite-dimensional Bessel inequality, summed over matrix rows. -/
theorem orthonormal_matrix_image_bound {n k : ℕ} (T : Fin n → Fin n → ℝ)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) (hv : Orthonormal ℝ v) :
    (∑ i, ∑ a, (∑ j, T i j*v a j)^2) ≤ ∑ i, ∑ j, (T i j)^2 := by
  apply Finset.sum_le_sum
  intro i hi
  let row : EuclideanSpace ℝ (Fin n) := fun j => T i j
  have hh := hv.sum_inner_products_le (s := Finset.univ) row
  rw [PiLp.norm_sq_eq_of_L2] at hh
  simpa only [PiLp.inner_apply,Real.norm_eq_abs,sq_abs,row,mul_comm] using hh

theorem orthonormal_eigenvalue_square_sum {n k : ℕ} (T : Fin n → Fin n → ℝ)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) (ev : Fin k → ℝ)
    (hv : Orthonormal ℝ v)
    (heigen : ∀ a i, (∑ j, T i j*v a j)=ev a*v a i) :
    (∑ a, (ev a)^2) ≤ ∑ i, ∑ j, (T i j)^2 := by
  have hb := orthonormal_matrix_image_bound T v hv
  have hnorm (a : Fin k) : (∑ i, (v a i)^2)=1 := by
    have hh := PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ) (v a)
    rw [hv.norm_eq_one a] at hh
    simpa only [one_pow,Real.norm_eq_abs,sq_abs] using hh.symm
  have hid : (∑ i, ∑ a, (∑ j, T i j*v a j)^2) = ∑ a, (ev a)^2 := by
    simp_rw [heigen,mul_pow]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hnorm,mul_one]
  rw [hid] at hb
  exact hb

/-- A genuine eigenvector-family packing bound for normalized adjacency.
No uniform spectral gap, graphon limit, or component connectedness is assumed. -/
theorem normalized_eigenfamily_budget {n k : ℕ} (W : Fin n → Fin n → ℝ)
    (D : Fin n → ℝ) (d β : ℝ) (hd : 0 < d) (hβ : 0 ≤ β)
    (hW0 : ∀ i j, 0 ≤ W i j) (hW1 : ∀ i j, W i j ≤ 1)
    (hsym : ∀ i j, W i j=W j i)
    (hD : ∀ i, d ≤ D i) (hrow : ∀ i, D i=∑ j, W i j)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) (ev : Fin k → ℝ)
    (hv : Orthonormal ℝ v) (hEV : ∀ a, β ≤ ev a)
    (heigen : ∀ a i, (∑ j, (W i j/Real.sqrt (D i*D j))*v a j)=ev a*v a i) :
    (k : ℝ)*β^2*d ≤ (n : ℝ) := by
  have hD0 (i : Fin n) : 0 < D i := lt_of_lt_of_le hd (hD i)
  have hspectral := orthonormal_eigenvalue_square_sum
    (fun i j => W i j/Real.sqrt (D i*D j)) v ev hv heigen
  have hnorm : (∑ i, ∑ j, (W i j/Real.sqrt (D i*D j))^2) =
      ∑ i, ∑ j, (W i j)^2/(D i*D j) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [div_pow,Real.sq_sqrt (mul_pos (hD0 i) (hD0 j)).le]
  rw [hnorm] at hspectral
  have htrace := normalized_frobenius_bound W D d hd hW0 hW1 hsym hD hrow
  have hcount : (k : ℝ)*β^2 ≤ ∑ a, (ev a)^2 := by
    calc
      _ = ∑ _a : Fin k, β^2 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun a _ => by
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hEV a)) (add_nonneg (hβ.trans (hEV a)) hβ)])
  have hh : (k : ℝ)*β^2 ≤ (n : ℝ)/d := hcount.trans (hspectral.trans htrace)
  exact (le_div_iff₀ hd).mp hh

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.orthonormal_matrix_image_bound
#print axioms KuramotoCore.QuarterKernel.normalized_eigenfamily_budget
