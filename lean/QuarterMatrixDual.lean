import QuarterMomentRegion

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

def covariancePair (D : Fin 2→Fin 2→ℝ) (X t z C : Fin 4→ℝ) (e : Fin 4) : ℝ :=
  D 0 0*(X (edgeRight e)*t (edgeLeft e)-z (edgeLeft e))+
    (D 0 1+D 1 0)*C e+D 1 1*(X (edgeLeft e)*t (edgeRight e)-z (edgeRight e))

def responsePair (D : Fin 5→Fin 5→ℝ) (X t v : Fin 4→ℝ) (ω : ℝ) : ℝ :=
  D 0 0*ω+∑ i,((D 0 i.succ+D i.succ 0)*v i+D i.succ i.succ*X i*t i)

def gramMatrix {n k : ℕ} (G : Fin n→Fin k→ℝ) (i j : Fin n) : ℝ :=
  ∑ a,G i a*G j a

def rankOneMatrix {n : ℕ} (a : ℝ) (u : Fin n→ℝ) (i j : Fin n) : ℝ := a*u i*u j

def rankTwoMatrix {n : ℕ} (a b c : ℝ) (u v : Fin n→ℝ) (i j : Fin n) : ℝ :=
  a*u i*u j+b*u i*v j+b*v i*u j+c*v i*v j

theorem covariancePair_gram {k : ℕ} (G : Fin 2→Fin k→ℝ)
    (X t z C : Fin 4→ℝ) (e : Fin 4) :
    covariancePair (gramMatrix G) X t z C e=
      ∑ a,covarianceQuad X t z C e (fun i => G i a) := by
  simp only [covariancePair,gramMatrix,covarianceQuad,add_mul,
    Finset.sum_mul,Finset.mul_sum,pow_two,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem responsePair_gram {k : ℕ} (G : Fin 5→Fin k→ℝ)
    (X t v : Fin 4→ℝ) (ω : ℝ) :
    responsePair (gramMatrix G) X t v ω=
      ∑ a,responseQuad X t v ω (fun i => G i a) := by
  simp only [responsePair,gramMatrix,responseQuad,Fin.sum_univ_succ,Fin.sum_univ_zero,
    add_zero,add_mul,mul_add,Finset.sum_mul,Finset.mul_sum,pow_two,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem covariancePair_rankOne (a : ℝ) (u : Fin 2→ℝ)
    (X t z C : Fin 4→ℝ) (e : Fin 4) :
    covariancePair (rankOneMatrix a u) X t z C e=a*covarianceQuad X t z C e u := by
  simp only [covariancePair,rankOneMatrix,covarianceQuad]
  ring

theorem responsePair_rankOne (a : ℝ) (u : Fin 5→ℝ)
    (X t v : Fin 4→ℝ) (ω : ℝ) :
    responsePair (rankOneMatrix a u) X t v ω=a*responseQuad X t v ω u := by
  simp [responsePair,rankOneMatrix,responseQuad,Fin.sum_univ_succ]
  ring

theorem covariancePair_rankTwo (a b c : ℝ) (u v : Fin 2→ℝ)
    (X t z C : Fin 4→ℝ) (e : Fin 4) (ha : a≠0) :
    covariancePair (rankTwoMatrix a b c u v) X t z C e=
      a*covarianceQuad X t z C e (fun i => u i+(b/a)*v i)+
        ((a*c-b^2)/a)*covarianceQuad X t z C e v := by
  simp only [covariancePair,rankTwoMatrix,covarianceQuad]
  field_simp [ha]
  ring

theorem responsePair_rankTwo (a b c : ℝ) (u v : Fin 5→ℝ)
    (X t w : Fin 4→ℝ) (ω : ℝ) (ha : a≠0) :
    responsePair (rankTwoMatrix a b c u v) X t w ω=
      a*responseQuad X t w ω (fun i => u i+(b/a)*v i)+
        ((a*c-b^2)/a)*responseQuad X t w ω v := by
  simp [responsePair,rankTwoMatrix,responseQuad,Fin.sum_univ_succ]
  field_simp [ha]
  ring

def matrixH (D : Fin 4→Fin 2→Fin 2→ℝ) (YC YS : Fin 5→Fin 5→ℝ) : Fin 4→Fin 4→ℝ :=
  ![![YC 1 1+YS 1 1,D 0 0 0,0,D 3 1 1],
    ![D 0 1 1,YC 2 2+YS 2 2,D 1 0 0,0],
    ![0,D 1 1 1,YC 3 3+YS 3 3,D 2 0 0],
    ![D 3 0 0,0,D 2 1 1,YC 4 4+YS 4 4]]

def matrixZ (β γ : Fin 4→ℝ) (D : Fin 4→Fin 2→Fin 2→ℝ)
    (YC YS : Fin 5→Fin 5→ℝ) (i : Fin 4) : ℝ :=
  β i-γ i-(![D 0 0 0+D 3 1 1,D 0 1 1+D 1 0 0,D 1 1 1+D 2 0 0,D 2 1 1+D 3 0 0] i)+
    (![0,2,0,-2] i)*(YC 0 i.succ+YC i.succ 0)+
    (![-2,0,2,0] i)*(YS 0 i.succ+YS i.succ 0)

def matrixC (D : Fin 4→Fin 2→Fin 2→ℝ) (YC YS : Fin 5→Fin 5→ℝ) (e : Fin 4) : ℝ :=
  D e 0 1+D e 1 0+
    (∑ i,((![![(-1:ℝ),0,0,1],![-1,-1,0,0],![0,-1,1,0],![0,0,1,1]] : Fin 4→Fin 4→ℝ) i e)*
      (YC 0 i.succ+YC i.succ 0))+
    (∑ i,((![![1,0,0,1],![1,-1,0,0],![0,-1,-1,0],![0,0,-1,1]] : Fin 4→Fin 4→ℝ) i e)*
      (YS 0 i.succ+YS i.succ 0))

def matrixCertificate (X lo hi β γ : Fin 4→ℝ) (D : Fin 4→Fin 2→Fin 2→ℝ)
    (YC YS : Fin 5→Fin 5→ℝ) (t z C : Fin 4→ℝ) (ω : ℝ) : ℝ :=
  (∑ i,(β i*(z i-lo i*t i)+γ i*(hi i*t i-z i)))+
    (∑ e,covariancePair (D e) X t z C e)+
    responsePair YC X t (cosineMoment z C) ω+responsePair YS X t (sineMoment z C) ω

set_option maxHeartbeats 4000000 in
theorem matrixCertificate_identity (X lo hi β γ : Fin 4→ℝ)
    (D : Fin 4→Fin 2→Fin 2→ℝ) (YC YS : Fin 5→Fin 5→ℝ)
    (t z C : Fin 4→ℝ) (ω : ℝ) :
    matrixCertificate X lo hi β γ D YC YS t z C ω=
      (YC 0 0+YS 0 0)*ω+
      (∑ i,linearSlope (fun _ => 0) β γ (matrixH D YC YS) X lo hi i*t i)+
      (∑ i,matrixZ β γ D YC YS i*z i)+(∑ e,matrixC D YC YS e*C e) := by
  have hsucc : ∀ i : Fin 4,i.succ=(![1,2,3,4] : Fin 4→Fin 5) i := by
    intro i
    fin_cases i <;> rfl
  norm_num [matrixCertificate,covariancePair,responsePair,matrixH,matrixZ,matrixC,
    linearSlope,cosineMoment,sineMoment,edgeLeft,edgeRight,hsucc,Fin.sum_univ_succ]
  simp
  ring

theorem matrix_linear_nonnegative (X lo hi β γ : Fin 4→ℝ)
    (D : Fin 4→Fin 2→Fin 2→ℝ) (YC YS : Fin 5→Fin 5→ℝ)
    (t z C : Fin 4→ℝ) (ω : ℝ) (hf : MomentFeasible X lo hi t z C ω)
    (hβ : ∀ i,0≤β i) (hγ : ∀ i,0≤γ i)
    (hcov : ∀ e,0≤covariancePair (D e) X t z C e)
    (hc : 0≤responsePair YC X t (cosineMoment z C) ω)
    (hs : 0≤responsePair YS X t (sineMoment z C) ω)
    (hZ : ∀ i,matrixZ β γ D YC YS i=0) (hC : ∀ e,matrixC D YC YS e=0) :
    0≤(YC 0 0+YS 0 0)*ω+
      ∑ i,linearSlope (fun _ => 0) β γ (matrixH D YC YS) X lo hi i*t i := by
  have hl : 0≤∑ i,(β i*(z i-lo i*t i)+γ i*(hi i*t i-z i)) :=
    Finset.sum_nonneg (fun i _ => add_nonneg
      (mul_nonneg (hβ i) (sub_nonneg.mpr (hf.2.1 i)))
      (mul_nonneg (hγ i) (sub_nonneg.mpr (hf.2.2.1 i))))
  have hcov' : 0≤∑ e,covariancePair (D e) X t z C e :=
    Finset.sum_nonneg (fun e _ => hcov e)
  have hn : 0≤matrixCertificate X lo hi β γ D YC YS t z C ω :=
    add_nonneg (add_nonneg (add_nonneg hl hcov') hc) hs
  rw [matrixCertificate_identity] at hn
  simpa only [hZ,hC,zero_mul,Finset.sum_const_zero,add_zero] using hn

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.covariancePair_gram
#print axioms KuramotoCore.QuarterKernel.responsePair_gram
#print axioms KuramotoCore.QuarterKernel.covariancePair_rankOne
#print axioms KuramotoCore.QuarterKernel.responsePair_rankOne
#print axioms KuramotoCore.QuarterKernel.covariancePair_rankTwo
#print axioms KuramotoCore.QuarterKernel.responsePair_rankTwo
#print axioms KuramotoCore.QuarterKernel.matrixCertificate_identity
#print axioms KuramotoCore.QuarterKernel.matrix_linear_nonnegative
