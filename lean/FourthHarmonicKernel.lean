import PhysicalDualEnvelope

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.PhysicalDual

def fourthKernel (κ c C : ℝ) : ℝ :=
  κ+2*c-2*c^2+C*(-κ*(2*c^2-1)+2*c-2*c^3)

theorem fourth_weight_pair (x y : ℝ) :
    (Real.sin (2*x))^2+(Real.sin (2*y))^2=
      1-Real.cos (2*(x+y))*Real.cos (2*(x-y)) := by
  have hh := Real.cos_add_cos (4*x) (4*y)
  rw [show (4*x+4*y)/2=2*(x+y) by ring,
    show (4*x-4*y)/2=2*(x-y) by ring] at hh
  rw [Real.sin_sq_eq_half_sub,Real.sin_sq_eq_half_sub,
    show 2*(2*x)=4*x by ring,show 2*(2*y)=4*y by ring]
  linarith only [hh]

theorem fourth_torque_pair (x y : ℝ) :
    (Real.sin (4*x)/2-Real.sin (4*y)/2)*Real.sin (x-y)=
      2*Real.cos (2*(x+y))*Real.cos (x-y)*(1-(Real.cos (x-y))^2) := by
  have hh := Real.sin_sub_sin (4*x) (4*y)
  rw [show (4*x+4*y)/2=2*(x+y) by ring,
    show (4*x-4*y)/2=2*(x-y) by ring,Real.sin_two_mul] at hh
  calc
    _ = 2*Real.cos (2*(x+y))*Real.cos (x-y)*(Real.sin (x-y))^2 := by
      linear_combination (Real.sin (x-y)/2)*hh
    _ = _ := by rw [Real.sin_sq]

theorem first_harmonic_distance (x y : ℝ) :
    (Real.cos x-Real.cos y)^2+(Real.sin x-Real.sin y)^2=
      2*(1-Real.cos (x-y)) := by
  rw [Real.cos_sub]
  nlinarith only [Real.sin_sq_add_cos_sq x,Real.sin_sq_add_cos_sq y]

/-- A globally periodic degree/force/trial family with exact C4 cancellations. -/
theorem fourth_field_kernel_identity (κ x y : ℝ) :
    κ*(Real.sin (2*x))^2+κ*(Real.sin (2*y))^2+
      (Real.sin (4*x)/2-Real.sin (4*y)/2)*Real.sin (x-y)+
      Real.cos (x-y)*((Real.cos x-Real.cos y)^2+(Real.sin x-Real.sin y)^2)=
      fourthKernel κ (Real.cos (x-y)) (Real.cos (2*(x+y))) := by
  rw [← mul_add κ,fourth_weight_pair,fourth_torque_pair,first_harmonic_distance,
    Real.cos_two_mul (x-y)]
  unfold fourthKernel
  ring

theorem fourth_corner_values (κ : ℝ) :
    fourthKernel κ 1 1=0 ∧ fourthKernel κ 0 (-1)=0 ∧ fourthKernel κ (-1) 1= -4 := by
  norm_num [fourthKernel]
  ring

theorem localMinimum_fourth_harmonic_envelope {n : ℕ} (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ)
    (κ d : ℝ) (hκ : 0≤κ) (hd : ∀ i,d≤(G.degree i:ℝ)+1) :
    2*d*(∑ i,κ*(Real.sin (2*θ i))^2)≤
      ∑ i,∑ j,max (fourthKernel κ (Real.cos (θ i-θ j))
        (Real.cos (2*(θ i+θ j)))) 0 := by
  let a : Phase n := fun i => κ*(Real.sin (2*θ i))^2
  let f : Phase n := fun i => Real.sin (4*θ i)/2
  let v : Fin 2 → Phase n := ![fun i => Real.cos (θ i),fun i => Real.sin (θ i)]
  have hh := localMinimum_clipped_kernel G h a f v d
    (fun i => mul_nonneg hκ (sq_nonneg _)) hd
  have hid (i j : Fin n) : kernel θ a f v i j=
      fourthKernel κ (Real.cos (θ i-θ j)) (Real.cos (2*(θ i+θ j))) := by
    unfold kernel
    rw [Fin.sum_univ_two]
    change κ*(Real.sin (2*θ i))^2+κ*(Real.sin (2*θ j))^2+
      (Real.sin (4*θ i)/2-Real.sin (4*θ j)/2)*Real.sin (θ i-θ j)+
      (Real.cos (θ i-θ j)*(Real.cos (θ i)-Real.cos (θ j))^2+
        Real.cos (θ i-θ j)*(Real.sin (θ i)-Real.sin (θ j))^2)=_
    rw [← mul_add (Real.cos (θ i-θ j))]
    exact fourth_field_kernel_identity κ (θ i) (θ j)
  simp_rw [hid] at hh
  exact hh

end KuramotoCore.Round12.PhysicalDual

end

#print axioms KuramotoCore.Round12.PhysicalDual.fourth_field_kernel_identity
#print axioms KuramotoCore.Round12.PhysicalDual.fourth_corner_values
#print axioms KuramotoCore.Round12.PhysicalDual.localMinimum_fourth_harmonic_envelope
