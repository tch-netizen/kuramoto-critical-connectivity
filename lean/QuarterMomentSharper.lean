import QuarterMomentRegion

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

theorem certificateValue_remove_alpha (X lo hi α β γ : Fin 4→ℝ)
    (G : Fin 4→Fin 2→Fin 2→ℝ) (δ sgn : Fin 4→ℝ)
    (GC GS : Fin 5→Fin 5→ℝ) (t z C : Fin 4→ℝ) (ω : ℝ) :
    certificateValue X lo hi α β γ G δ sgn GC GS t z C ω =
      certificateValue X lo hi (fun _ => 0) β γ G δ sgn GC GS t z C ω+
        ∑ i,α i*t i := by
  have hh : (∑ i,(α i*t i+β i*(z i-lo i*t i)+γ i*(hi i*t i-z i))) =
      (∑ i,((0:ℝ)*t i+β i*(z i-lo i*t i)+γ i*(hi i*t i-z i)))+
        ∑ i,α i*t i := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  simp only [certificateValue]
  rw [hh]
  ring

theorem linear_certificate_bound_without_alpha (X lo hi α β γ : Fin 4→ℝ)
    (G : Fin 4→Fin 2→Fin 2→ℝ) (δ sgn : Fin 4→ℝ)
    (GC GS : Fin 5→Fin 5→ℝ) (H : Fin 4→Fin 4→ℝ)
    (t z C : Fin 4→ℝ) (ω scale bound : ℝ)
    (hβ : ∀ i,0≤β i) (hγ : ∀ i,0≤γ i)
    (hs : 0<scale) (hf : MomentFeasible X lo hi t z C ω)
    (hid : certificateValue X lo hi α β γ G δ sgn GC GS t z C ω=
      scale*ω+∑ i,linearSlope α β γ H X lo hi i*t i)
    (hregion : ∀ i,linearSlope (fun _ => 0) β γ H X lo hi i≤ -bound*scale*X i) :
    bound≤ω := by
  apply linear_certificate_bound X lo hi (fun _ => 0) β γ G δ sgn GC GS H t z C ω
    scale bound (fun _ => le_rfl) hβ hγ hs hf _ hregion
  have heq := certificateValue_remove_alpha X lo hi α β γ G δ sgn GC GS t z C ω
  have hh : (∑ i,linearSlope α β γ H X lo hi i*t i)=
      (∑ i,linearSlope (fun _ => 0) β γ H X lo hi i*t i)+∑ i,α i*t i := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [linearSlope]
    ring
  rw [hid,hh] at heq
  linarith only [heq]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.certificateValue_remove_alpha
#print axioms KuramotoCore.QuarterKernel.linear_certificate_bound_without_alpha
