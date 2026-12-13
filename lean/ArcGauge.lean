import ArcDefs
import QuarterOffsets

open scoped BigOperators
noncomputable section
namespace KuramotoCore.Round12.Arc
open QuarterOffsets
variable {n : ℕ}

def atOffset (j : Fin 4) (t : ℝ) : Point := ⟨j, Real.cos t, Real.sin t⟩

theorem atOffset_valid (j : Fin 4) (t : ℝ) (ht : |t|≤Real.pi/4) :
    (atOffset j t).Valid := by
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  have hp := Real.pi_pos
  have hu : 0<Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have h2 : 0≤Real.cos (2*t) := Real.cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩
  rw [Real.cos_two_mul] at h2
  refine ⟨hu,by simpa only [atOffset,add_comm] using Real.sin_sq_add_cos_sq t,?_⟩
  change |Real.sin t|≤Real.cos t
  nlinarith only [h2,hu,Real.sin_sq_add_cos_sq t,sq_abs (Real.sin t),abs_nonneg (Real.sin t)]

theorem atOffset_angle (j : Fin 4) (t θ α : ℝ) (m : ℤ)
    (he : θ=α+QuarterSupport.angle j+t+(2*Real.pi)*(m:ℝ)) :
    Real.cos (θ-α)=FCos 0 (atOffset j t) ∧ Real.sin (θ-α)=FSin 0 (atOffset j t) := by
  have hr : θ-α=QuarterSupport.angle j+t+(m:ℝ)*(2*Real.pi) := by rw [he]; ring
  obtain ⟨hc,hs⟩ := QuarterSupport.angle_trig j
  rw [hr,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi,Real.cos_add,Real.sin_add,hc,hs]
  simp only [FCos,FSin,atOffset,sub_zero]
  exact ⟨rfl,rfl⟩

theorem atOffset_phi (j : Fin 4) (t : ℝ) (ht : |t|≤Real.pi/4) :
    (atOffset j t).D*(atOffset j t).phi=Real.sin t-Real.sin (4*t)/4 := by
  have hu : 0<Real.cos t := (atOffset_valid j t ht).pos
  have hu' : 0<1+Real.cos t := by linarith
  unfold Point.D Point.phi Point.z
  simp only [atOffset]
  rw [show 4*t=2*(2*t) by ring,Real.sin_two_mul (2*t),Real.sin_two_mul t,Real.cos_two_mul t]
  have he : (Real.sin t)^2=(1-Real.cos t)*(1+Real.cos t) := by
    nlinarith only [Real.sin_sq_add_cos_sq t]
  rw [he]
  field_simp
  ring

theorem aligned_points (hn : 0<n) (θ : Phase n)
    (hq : (9/10:ℝ)*(n:ℝ)≤Real.sqrt (orderNormSq (fun i=>4*θ i))) :
    ∃ α : ℝ, ∃ P : Fin n → Point, (∀i,(P i).Valid) ∧
      (∀i,Real.cos (θ i-α)=FCos 0 (P i) ∧ Real.sin (θ i-α)=FSin 0 (P i)) ∧
      measure (fun i=>(P i).D*(P i).u)≤1/20 ∧
      measure (fun i=>(P i).x)=measure (fun i=>(P i).D*(P i).phi) ∧
      ((∀i,(P i).x=0) → orderNormSq (fun i=>4*θ i)=(n:ℝ)^2) := by
  obtain ⟨α,j,m,t,ht,hθ,hs,hv⟩ := exists_aligned_decomposition θ
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  let P := fun i=>atOffset (j i) (t i)
  refine ⟨α,P,fun i=>atOffset_valid _ _ (ht i),fun i=>atOffset_angle _ _ _ _ _ (hθ i),?_,?_,?_⟩
  · have he (i : Fin n) : (P i).D*(P i).u=Real.sin (2*t i)^2/4 := by
      rw [Real.sin_two_mul]
      simp only [P,Point.D,atOffset]
      ring
    simp only [measure,Quartic.av,he,←Finset.sum_div,hv]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hn').mpr (by linarith only [hq])
  · have he (i : Fin n) : (P i).D*(P i).phi=Real.sin (t i)-Real.sin (4*t i)/4 :=
      atOffset_phi _ _ (ht i)
    simp only [measure,Quartic.av,he,Finset.sum_sub_distrib,← Finset.sum_div,hs,
      zero_div,sub_zero]
    rfl
  · intro hx
    have h0 (i : Fin n) : Real.sin (2*t i)^2=0 := by
      rw [Real.sin_two_mul,show Real.sin (t i)=0 from hx i]
      ring
    simp only [h0,Finset.sum_const_zero] at hv
    have he : Real.sqrt (orderNormSq (fun i=>4*θ i))=(n:ℝ) := by linarith only [hv]
    rw [← he,Real.sq_sqrt (orderNormSq_nonneg _)]

end KuramotoCore.Round12.Arc
end

#print axioms KuramotoCore.Round12.Arc.aligned_points
