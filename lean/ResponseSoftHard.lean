import QuarterMatrixPositive
import Mathlib.LinearAlgebra.Matrix.PosDef

open scoped BigOperators

noncomputable section

namespace KuramotoCore.QuarterKernel

def responseSoftVector {m : ℕ} (D : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (i : Fin (m+1)) : ℝ := D i 0/D 0 0

def responseHardMatrix {m : ℕ} (D : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun i j=>D i j-D i 0*D 0 j/D 0 0

def responseProjection {m : ℕ} (D : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun i j=>(if i=j then 1 else 0)-(if i=0 then D 0 j/D 0 0 else 0)

theorem responseSoftVector_zero {m : ℕ} (D : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (ha : D 0 0≠0) : responseSoftVector D 0=1 := by
  exact div_self ha

theorem responseHardMatrix_zero_row {m : ℕ} (D : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (ha : D 0 0≠0) (j : Fin (m+1)) : responseHardMatrix D 0 j=0 := by
  unfold responseHardMatrix
  field_simp [ha]

theorem responseHardMatrix_zero_column {m : ℕ} (D : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (ha : D 0 0≠0) (i : Fin (m+1)) : responseHardMatrix D i 0=0 := by
  unfold responseHardMatrix
  field_simp [ha]

theorem response_mul_projection {m : ℕ} (D : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) :
    D*responseProjection D=responseHardMatrix D := by
  ext i j
  simp only [Matrix.mul_apply,responseProjection,mul_sub,mul_ite,mul_one,mul_zero,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,responseHardMatrix]
  ring

theorem response_projection_hard {m : ℕ} (D : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (ha : D 0 0≠0) : Matrix.conjTranspose (responseProjection D)*responseHardMatrix D=responseHardMatrix D := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,responseProjection,
    sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,responseHardMatrix_zero_row D ha,mul_zero,sub_zero]

theorem responseHardMatrix_congruence {m : ℕ} (D : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (ha : D 0 0≠0) : Matrix.conjTranspose (responseProjection D)*D*responseProjection D=responseHardMatrix D := by
  rw [Matrix.mul_assoc,response_mul_projection,response_projection_hard D ha]

/-- A positive leading coefficient isolates one soft-containing trial. The
remaining PSD matrix has identically zero soft row and column. -/
theorem responseHardMatrix_posSemidef {m : ℕ} (D : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hD : D.PosSemidef) (ha : 0<D 0 0) : (responseHardMatrix D).PosSemidef := by
  have hh := hD.conjTranspose_mul_mul_same (responseProjection D)
  rw [responseHardMatrix_congruence D ha.ne'] at hh
  exact hh

theorem response_soft_hard_identity {m : ℕ} (D : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hD : D.IsHermitian) (ha : D 0 0≠0) (i j : Fin (m+1)) :
    D i j=D 0 0*responseSoftVector D i*responseSoftVector D j+responseHardMatrix D i j := by
  have hs : D j 0=D 0 j := by
    have hh := congrArg (fun A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ=>A 0 j) hD
    simpa only [Matrix.conjTranspose_apply,star_trivial] using hh
  unfold responseSoftVector responseHardMatrix
  rw [hs]
  field_simp [ha]

theorem responseSoftVector_bound {m : ℕ} (D : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (ha : 1/4≤D 0 0) (L : ℝ) (hL : 0≤L) (i : Fin (m+1))
    (hi : |D i 0|≤L) : |responseSoftVector D i|≤4*L := by
  have hap : 0<D 0 0 := by linarith
  rw [responseSoftVector,abs_div,abs_of_pos hap]
  apply (div_le_iff₀ hap).mpr
  have hh := mul_le_mul_of_nonneg_right ha hL
  nlinarith only [hi,hh]

theorem responseHardMatrix_bound {m : ℕ} (D : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (ha : 1/4≤D 0 0) (M L : ℝ) (hL : 0≤L) (i j : Fin (m+1))
    (hij : |D i j|≤M) (hi : |D i 0|≤L) (hj : |D 0 j|≤L) :
    |responseHardMatrix D i j|≤M+4*L^2 := by
  have hap : 0<D 0 0 := by linarith
  have hprod : |D i 0*D 0 j|≤L^2 := by
    rw [abs_mul]
    have hh := mul_le_mul hi hj (abs_nonneg _) hL
    nlinarith only [hh]
  have hdiv : |D i 0*D 0 j/D 0 0|≤4*L^2 := by
    rw [abs_div,abs_of_pos hap]
    apply (div_le_iff₀ hap).mpr
    have hh := mul_le_mul_of_nonneg_right ha (sq_nonneg L)
    nlinarith only [hprod,hh]
  unfold responseHardMatrix
  exact (abs_sub _ _).trans (add_le_add hij hdiv)

/-- The matrix dual can be evaluated as one soft-containing response and a
nonnegative hard remainder, without asserting separate response feasibility. -/
theorem responsePair_soft_hard (D : Matrix (Fin 5) (Fin 5) ℝ)
    (hD : D.IsHermitian) (ha : D 0 0≠0) (X t v : Fin 4 → ℝ) (ω : ℝ) :
    responsePair D X t v ω=
      D 0 0*responseQuad X t v ω (responseSoftVector D)+
      ∑ i,responseHardMatrix D i.succ i.succ*X i*t i := by
  have h0i (i : Fin 4) := response_soft_hard_identity D hD ha 0 i.succ
  have hi0 (i : Fin 4) := response_soft_hard_identity D hD ha i.succ 0
  have hii (i : Fin 4) := response_soft_hard_identity D hD ha i.succ i.succ
  unfold responsePair responseQuad
  rw [responseSoftVector_zero D ha]
  simp only [one_pow,mul_one,Finset.mul_sum]
  simp_rw [h0i,hi0,hii,responseHardMatrix_zero_row D ha,responseHardMatrix_zero_column D ha,
    responseSoftVector_zero D ha]
  simp only [one_mul,mul_one,add_zero,Finset.sum_add_distrib]

  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  ring

end KuramotoCore.QuarterKernel

end

#print axioms KuramotoCore.QuarterKernel.responseHardMatrix_posSemidef
#print axioms KuramotoCore.QuarterKernel.response_soft_hard_identity
#print axioms KuramotoCore.QuarterKernel.responsePair_soft_hard
