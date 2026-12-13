import ArrowSchur

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

def edgeLeft : Fin 4→Fin 4 := ![0,1,2,3]
def edgeRight : Fin 4→Fin 4 := ![1,2,3,0]

def cosineMoment (z C : Fin 4→ℝ) : Fin 4→ℝ :=
  ![-C 0+C 3,2*z 1-C 0-C 1,-C 1+C 2,-2*z 3+C 3+C 2]
def sineMoment (z C : Fin 4→ℝ) : Fin 4→ℝ :=
  ![-2*z 0+C 0+C 3,C 0-C 1,2*z 2-C 1-C 2,C 3-C 2]

def covarianceQuad (X t z C : Fin 4→ℝ) (e : Fin 4) (y : Fin 2→ℝ) : ℝ :=
  (X (edgeRight e)*t (edgeLeft e)-z (edgeLeft e))*(y 0)^2+
    2*C e*y 0*y 1+(X (edgeLeft e)*t (edgeRight e)-z (edgeRight e))*(y 1)^2

def responseQuad (X t v : Fin 4→ℝ) (ω : ℝ) (y : Fin 5→ℝ) : ℝ :=
  ω*(y 0)^2+2*y 0*(∑ i,v i*y i.succ)+∑ i,X i*t i*(y i.succ)^2

def MomentFeasible (X lo hi : Fin 4→ℝ) (t z C : Fin 4→ℝ) (ω : ℝ) : Prop :=
  (∀ i,0≤t i) ∧ (∀ i,lo i*t i≤z i) ∧ (∀ i,z i≤hi i*t i) ∧
  (∑ i,X i*t i)=1 ∧
  (∀ e y,0≤covarianceQuad X t z C e y) ∧
  (∀ y,0≤responseQuad X t (cosineMoment z C) ω y) ∧
  (∀ y,0≤responseQuad X t (sineMoment z C) ω y)

def certificateValue (X lo hi α β γ : Fin 4→ℝ)
    (G : Fin 4→Fin 2→Fin 2→ℝ) (δ : Fin 4→ℝ) (sgn : Fin 4→ℝ)
    (GC GS : Fin 5→Fin 5→ℝ) (t z C : Fin 4→ℝ) (ω : ℝ) : ℝ :=
  (∑ i,(α i*t i+β i*(z i-lo i*t i)+γ i*(hi i*t i-z i)))+
  (∑ e,∑ k,covarianceQuad X t z C e (fun i => G e i k))+
  (∑ e,|δ e| * covarianceQuad X t z C e ![1,sgn e])+
  (∑ k,responseQuad X t (cosineMoment z C) ω (fun i => GC i k))+
  (∑ k,responseQuad X t (sineMoment z C) ω (fun i => GS i k))

theorem certificateValue_nonneg (X lo hi α β γ : Fin 4→ℝ)
    (G : Fin 4→Fin 2→Fin 2→ℝ) (δ sgn : Fin 4→ℝ)
    (GC GS : Fin 5→Fin 5→ℝ) (t z C : Fin 4→ℝ) (ω : ℝ)
    (hα : ∀ i,0≤α i) (hβ : ∀ i,0≤β i) (hγ : ∀ i,0≤γ i)
    (hf : MomentFeasible X lo hi t z C ω) :
    0≤certificateValue X lo hi α β γ G δ sgn GC GS t z C ω := by
  obtain ⟨ht,hlo,hhi,_,hcov,hcos,hsin⟩ := hf
  unfold certificateValue
  have hlin : 0≤∑ i,(α i*t i+β i*(z i-lo i*t i)+γ i*(hi i*t i-z i)) :=
    Finset.sum_nonneg (fun i _ => add_nonneg
      (add_nonneg (mul_nonneg (hα i) (ht i)) (mul_nonneg (hβ i) (sub_nonneg.mpr (hlo i))))
      (mul_nonneg (hγ i) (sub_nonneg.mpr (hhi i))))
  have hgram : 0≤∑ e,∑ k,covarianceQuad X t z C e (fun i => G e i k) :=
    Finset.sum_nonneg (fun e _ => Finset.sum_nonneg (fun k _ => hcov e _))
  have hcorr : 0≤∑ e,|δ e| * covarianceQuad X t z C e ![1,sgn e] :=
    Finset.sum_nonneg (fun e _ => mul_nonneg (abs_nonneg _) (hcov e _))
  have hcos' : 0≤∑ k,responseQuad X t (cosineMoment z C) ω (fun i => GC i k) :=
    Finset.sum_nonneg (fun k _ => hcos _)
  have hsin' : 0≤∑ k,responseQuad X t (sineMoment z C) ω (fun i => GS i k) :=
    Finset.sum_nonneg (fun k _ => hsin _)
  linarith only [hlin,hgram,hcorr,hcos',hsin']

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.certificateValue_nonneg
