import QuarterMomentSDP

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

def linearSlope (α β γ : Fin 4→ℝ) (H : Fin 4→Fin 4→ℝ)
    (X lo hi : Fin 4→ℝ) (i : Fin 4) : ℝ :=
  α i-β i*lo i+γ i*hi i+∑ j,H i j*X j

theorem linear_certificate_bound (X lo hi α β γ : Fin 4→ℝ)
    (G : Fin 4→Fin 2→Fin 2→ℝ) (δ sgn : Fin 4→ℝ)
    (GC GS : Fin 5→Fin 5→ℝ) (H : Fin 4→Fin 4→ℝ)
    (t z C : Fin 4→ℝ) (ω scale bound : ℝ)
    (hα : ∀ i,0≤α i) (hβ : ∀ i,0≤β i) (hγ : ∀ i,0≤γ i)
    (hs : 0<scale) (hf : MomentFeasible X lo hi t z C ω)
    (hid : certificateValue X lo hi α β γ G δ sgn GC GS t z C ω=
      scale*ω+∑ i,linearSlope α β γ H X lo hi i*t i)
    (hregion : ∀ i,linearSlope α β γ H X lo hi i≤ -bound*scale*X i) : bound≤ω := by
  have hn := certificateValue_nonneg X lo hi α β γ G δ sgn GC GS t z C ω hα hβ hγ hf
  rw [hid] at hn
  have hb : (∑ i,linearSlope α β γ H X lo hi i*t i)≤ -bound*scale := by
    calc
      _ ≤ ∑ i,(-bound*scale*X i)*t i :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hregion i) (hf.1 i))
      _ = -bound*scale*(∑ i,X i*t i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = -bound*scale := by rw [hf.2.2.2.1,mul_one]
  nlinarith only [hn,hb,hs]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.linear_certificate_bound
