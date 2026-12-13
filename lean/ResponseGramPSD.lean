import QuarterMatrixPositive
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

theorem gramMatrix_posSemidef {n k : ℕ} (G : Fin n → Fin k → ℝ) :
    Matrix.PosSemidef (gramMatrix G) := by
  simpa only [gramMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose G

theorem rankOneMatrix_posSemidef {n : ℕ} (a : ℝ) (u : Fin n → ℝ) (ha : 0≤a) :
    Matrix.PosSemidef (rankOneMatrix a u) := by
  let G : Fin n → Fin 1 → ℝ := fun i _=>Real.sqrt a*u i
  have he : gramMatrix G=rankOneMatrix a u := by
    funext i j
    simp only [gramMatrix,Fin.sum_univ_one,G,rankOneMatrix]
    calc
      _ = (Real.sqrt a)^2*u i*u j := by ring
      _ = _ := by rw [Real.sq_sqrt ha]
  rw [← he]
  exact gramMatrix_posSemidef G

theorem rankTwoMatrix_posSemidef {n : ℕ} (a b c : ℝ) (u v : Fin n → ℝ)
    (ha : 0<a) (hd : 0≤a*c-b^2) : Matrix.PosSemidef (rankTwoMatrix a b c u v) := by
  have he : rankTwoMatrix a b c u v=
      rankOneMatrix a (fun i=>u i+(b/a)*v i)+rankOneMatrix ((a*c-b^2)/a) v := by
    funext i j
    simp only [Pi.add_apply,Matrix.add_apply,rankTwoMatrix,rankOneMatrix]
    field_simp [ha.ne']
    ring
  rw [he]
  exact (rankOneMatrix_posSemidef a _ ha.le).add
    (rankOneMatrix_posSemidef _ _ (div_nonneg hd ha.le))

theorem response_matrix_scale_posSemidef {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.PosSemidef) (r : ℝ) (hr : 0≤r) : (r • D).PosSemidef := by
  constructor
  · ext i j
    have hh := congrFun (congrFun hD.1 i) j
    simpa only [Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,star_trivial] using
      congrArg (fun x : ℝ=>r*x) hh
  · intro x
    have hh := mul_nonneg hr (hD.2 x)
    simpa only [Matrix.mulVec,dotProduct,Pi.star_apply,star_trivial,
      Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc,mul_left_comm] using hh

theorem response_matrix_bary_posSemidef {n k : ℕ}
    (D : Fin k → Matrix (Fin n) (Fin n) ℝ) (r : Fin k → ℝ)
    (hD : ∀ v,(D v).PosSemidef) (hr : ∀ v,0≤r v) :
    Matrix.PosSemidef (fun i j=>∑ v,r v*D v i j) := by
  classical
  have hs (S : Finset (Fin k)) : (∑ v∈S,r v • D v).PosSemidef := by
    induction S using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
    | @insert v S hv ih =>
      rw [Finset.sum_insert hv]
      exact (response_matrix_scale_posSemidef (D v) (hD v) (r v) (hr v)).add ih
  have he : (∑ v,r v • D v)=(fun i j=>∑ v,r v*D v i j) := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [← he]
  exact hs Finset.univ

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.rankTwoMatrix_posSemidef
#print axioms KuramotoCore.QuarterKernel.response_matrix_bary_posSemidef
