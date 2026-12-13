import QuarterMomentSharper

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

theorem linear_certificate_nonneg_without_alpha (X lo hi α β γ : Fin 4→ℝ)
    (G : Fin 4→Fin 2→Fin 2→ℝ) (δ sgn : Fin 4→ℝ)
    (GC GS : Fin 5→Fin 5→ℝ) (H : Fin 4→Fin 4→ℝ)
    (t z C : Fin 4→ℝ) (ω scale : ℝ)
    (hβ : ∀ i,0≤β i) (hγ : ∀ i,0≤γ i)
    (hf : MomentFeasible X lo hi t z C ω)
    (hid : certificateValue X lo hi α β γ G δ sgn GC GS t z C ω=
      scale*ω+∑ i,linearSlope α β γ H X lo hi i*t i) :
    0≤scale*ω+∑ i,linearSlope (fun _ => 0) β γ H X lo hi i*t i := by
  have hn := certificateValue_nonneg X lo hi (fun _ => 0) β γ G δ sgn GC GS
    t z C ω (fun _ => le_rfl) hβ hγ hf
  have heq := certificateValue_remove_alpha X lo hi α β γ G δ sgn GC GS t z C ω
  have hh : (∑ i,linearSlope α β γ H X lo hi i*t i)=
      (∑ i,linearSlope (fun _ => 0) β γ H X lo hi i*t i)+∑ i,α i*t i := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [linearSlope]
    ring
  rw [hid,hh] at heq
  linarith only [heq,hn]

theorem mixed_linear_certificate_bound {K : Type*} [Fintype K]
    (X t : Fin 4→ℝ) (scale weight : K→ℝ) (slope : K→Fin 4→ℝ)
    (ω bound : ℝ) (ht : ∀ i,0≤t i) (hnorm : (∑ i,X i*t i)=1)
    (hw : ∀ k,0≤weight k) (hs : 0<∑ k,weight k*scale k)
    (hc : ∀ k,0≤scale k*ω+∑ i,slope k i*t i)
    (hregion : ∀ i,(∑ k,weight k*slope k i)≤
      -bound*(∑ k,weight k*scale k)*X i) : bound≤ω := by
  have hn : 0≤∑ k,weight k*(scale k*ω+∑ i,slope k i*t i) :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hw k) (hc k))
  have he : (∑ k,weight k*(scale k*ω+∑ i,slope k i*t i)) =
      (∑ k,weight k*scale k)*ω+∑ i,(∑ k,weight k*slope k i)*t i := by
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      ring
    · apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro k hk
      ring
  rw [he] at hn
  have hb : (∑ i,(∑ k,weight k*slope k i)*t i)≤
      -bound*(∑ k,weight k*scale k) := by
    calc
      _ ≤ ∑ i,(-bound*(∑ k,weight k*scale k)*X i)*t i :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hregion i) (ht i))
      _ = -bound*(∑ k,weight k*scale k)*(∑ i,X i*t i) := by
        rw [Finset.mul_sum Finset.univ (fun i : Fin 4 => X i*t i)
          (-bound*(∑ k,weight k*scale k))]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = -bound*(∑ k,weight k*scale k) := by rw [hnorm,mul_one]
  nlinarith only [hn,hb,hs]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.linear_certificate_nonneg_without_alpha
#print axioms KuramotoCore.QuarterKernel.mixed_linear_certificate_bound
