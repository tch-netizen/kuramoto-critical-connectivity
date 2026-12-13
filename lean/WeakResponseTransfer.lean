import RootResponsePSD
import QuarterMomentNormalization

open scoped BigOperators
namespace KuramotoCore.QuarterKernel
open RootResponseControl RootStrayCompatibility

noncomputable def responseTrial (D : Matrix (Fin 5) (Fin 5) ℝ) (i : Fin 4) : ℝ :=
  responseSoftVector D i.succ

def trialValue (S T V r : Fin 4 → ℝ) (E : ℝ) : ℝ :=
  E+2*(∑ i,V i*r i)+∑ i,S i*T i*(r i)^2

theorem response_trial_le (D : Matrix (Fin 5) (Fin 5) ℝ)
    (hD : D.PosSemidef) (ha : 0<D 0 0) (S T V : Fin 4→ℝ) (E : ℝ)
    (hST : ∀i,0≤S i*T i) :
    D 0 0*trialValue S T V (responseTrial D) E ≤ responsePair D S T V E := by
  have hh := responseHardMatrix_posSemidef D hD ha
  have hp : 0≤∑ i : Fin 4,responseHardMatrix D i.succ i.succ*S i*T i := by
    apply Finset.sum_nonneg
    intro i _
    have hd : 0≤responseHardMatrix D i.succ i.succ := by
      simpa using hh.2 (Pi.single i.succ 1)
    rw [mul_assoc]
    exact mul_nonneg hd (hST i)
  rw [responsePair_soft_hard D hD.1 ha.ne']
  simp only [responseQuad,responseSoftVector_zero D ha.ne',one_pow,mul_one,trialValue,responseTrial]
  exact le_add_of_nonneg_right hp

theorem weighted_trial_transfer (s : Fin 3) (r S T Z C : Fin 4→ℝ) (E d : ℝ)
    (hr : ∀v,0≤r v) (hs : (∑v,r v)=1) (hST : ∀i,0≤S i*T i)
    (hjoint : ∀ f g : Fin 4→ℝ,(∀i,|f i|≤4) → (∀i,|g i|≤4) →
      -d*E≤cosWeight s r*trialValue S T (cosineMoment Z C) f E+
        sinWeight s r*trialValue S T (sineMoment Z C) g E) :
    -d*E≤responsePair (cosResponse s r) S T (cosineMoment Z C) E+
      responsePair (sinResponse s r) S T (sineMoment Z C) E := by
  have hc : cosWeight s r=cosResponse s r 0 0 := by fin_cases s <;> rfl
  have ht : sinWeight s r=sinResponse s r 0 0 := by fin_cases s <;> rfl
  have hb := weight_bounds s r hr hs
  have hp := hjoint (responseTrial (cosResponse s r)) (responseTrial (sinResponse s r))
    (fun i => (cos_normalized_bounds s r hr hs).1 i.succ)
    (fun i => (sin_normalized_bounds s r hr hs).1 i.succ)
  rw [hc,ht] at hp
  exact hp.trans (add_le_add
    (response_trial_le _ (cos_response_psd s r hr) (by linarith only [hc,hb.1.1]) S T _ E hST)
    (response_trial_le _ (sin_response_psd s r hr) (by linarith only [ht,hb.2.1]) S T _ E hST))

end KuramotoCore.QuarterKernel
#print axioms KuramotoCore.QuarterKernel.weighted_trial_transfer
