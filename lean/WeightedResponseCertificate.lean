import QuarterMatrixDual

open scoped BigOperators
namespace KuramotoCore.QuarterKernel

theorem responsePair_weighted (D : Fin 4→Fin 5→Fin 5→ℝ) (r X t v : Fin 4→ℝ) (ω : ℝ) :
    responsePair (fun i j => ∑k,r k*D k i j) X t v ω=
      ∑k,r k*responsePair (D k) X t v ω := by
  simp only [responsePair,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  ring

/-- Only the combined response of the shared barycentric dual is required.
No individual arrow feasibility or vertex-response positivity is assumed. -/
theorem weighted_matrix_certificate_lower
    (X lo hi t z C r : Fin 4→ℝ) (ω ε : ℝ)
    (β γ : Fin 4→Fin 4→ℝ) (D : Fin 4→Fin 4→Fin 2→Fin 2→ℝ)
    (YC YS : Fin 4→Fin 5→Fin 5→ℝ)
    (hr : ∀k,0≤r k) (hlo : ∀i,lo i*t i≤z i) (hhi : ∀i,z i≤hi i*t i)
    (hβ : ∀k i,0≤β k i) (hγ : ∀k i,0≤γ k i)
    (hcov : ∀k e,0≤covariancePair (D k e) X t z C e)
    (hZ : ∀k i,matrixZ (β k) (γ k) (D k) (YC k) (YS k) i=0)
    (hC : ∀k e,matrixC (D k) (YC k) (YS k) e=0)
    (hresponse : -ε≤
      responsePair (fun i j => ∑k,r k*YC k i j) X t (cosineMoment z C) ω+
      responsePair (fun i j => ∑k,r k*YS k i j) X t (sineMoment z C) ω) :
    -ε≤∑k,r k*((YC k 0 0+YS k 0 0)*ω+
      ∑i,linearSlope (fun _ => 0) (β k) (γ k) (matrixH (D k) (YC k) (YS k)) X lo hi i*t i) := by
  have hvertex (k : Fin 4) :
      responsePair (YC k) X t (cosineMoment z C) ω+
        responsePair (YS k) X t (sineMoment z C) ω≤
      (YC k 0 0+YS k 0 0)*ω+
        ∑i,linearSlope (fun _ => 0) (β k) (γ k) (matrixH (D k) (YC k) (YS k)) X lo hi i*t i := by
    have hid := matrixCertificate_identity X lo hi (β k) (γ k) (D k) (YC k) (YS k) t z C ω
    simp only [hZ,hC,zero_mul,Finset.sum_const_zero,add_zero] at hid
    have hl : 0≤∑i,(β k i*(z i-lo i*t i)+γ k i*(hi i*t i-z i)) :=
      Finset.sum_nonneg (fun i _ => add_nonneg
        (mul_nonneg (hβ k i) (sub_nonneg.mpr (hlo i)))
        (mul_nonneg (hγ k i) (sub_nonneg.mpr (hhi i))))
    have hc : 0≤∑e,covariancePair (D k e) X t z C e :=
      Finset.sum_nonneg (fun e _ => hcov k e)
    unfold matrixCertificate at hid
    linarith only [hid,hl,hc]
  have hs := Finset.sum_le_sum (fun k (_ : k∈Finset.univ) =>
    mul_le_mul_of_nonneg_left (hvertex k) (hr k))
  have hw : -ε≤∑k,r k*(responsePair (YC k) X t (cosineMoment z C) ω+
      responsePair (YS k) X t (sineMoment z C) ω) := by
    rw [responsePair_weighted,responsePair_weighted] at hresponse
    simpa only [mul_add,Finset.sum_add_distrib] using hresponse
  exact hw.trans hs

end KuramotoCore.QuarterKernel
#print axioms KuramotoCore.QuarterKernel.responsePair_weighted
#print axioms KuramotoCore.QuarterKernel.weighted_matrix_certificate_lower
