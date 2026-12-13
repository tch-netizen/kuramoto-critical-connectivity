import TangentCapacity
import TangentFaceForce

open scoped BigOperators
noncomputable section
namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

theorem internal_sine_zero (M : ℝ) (G : Graph n) (C : Finset (Fin n)) (t : Phase n) :
    av M C (fun i=>av M C (fun v=>closedEdge G i v*Real.sin (t i-t v)))=0 := by
  let f := fun i v=>closedEdge G i v*Real.sin (t i-t v)
  have hf (i v : Fin n) : f v i= -1*f i v := by
    dsimp [f]
    rw [closedEdge_symm G v i,← neg_sub (t i) (t v),Real.sin_neg]
    ring
  have ha := av_swap M C C f
  have hb (i : Fin n) : av M C (fun v=>f v i)= -1*av M C (f i) := by
    rw [← mul_av]
    exact av_congr (fun v _=>hf i v)
  simp only [hb,mul_av] at ha
  change av M C (fun i=>av M C (f i))=0
  linarith only [ha]

theorem current_step {M : ℝ} (hM : 0<M) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (α : ℝ) (j : Fin n→Fin 4)
    (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (hs : shift (masses M B j)≤1/10^30) (p : Fin 4) :
    |current M G B j t (p+3) p-current M G B j t p (p+1)|≤
      2*oppMass M G B j+2*externalMass M B := by
  let f := fun i=>av M (group B j p) (fun v=>closedEdge G i v*Real.sin (t i-t v))
  let g := fun q i=>av M (group B j q) (fun v=>closedEdge G i v*Real.cos (t i-t v))
  have ht : |av M (group B j p) (fun i=>f i-g (p+1) i+g (p+3) i)|≤
      av M (group B j p) (fun i=>oppRow M G B j i+externalMass M B) := by
    apply abs_av_le hM
    intro i hi
    have hh := tangent_force_row M hM G h B α j m t hθ i
    rw [(Finset.mem_filter.mp hi).2] at hh
    exact hh
  have hz : av M (group B j p) f=0 := internal_sine_zero M G _ t
  rw [av_add,av_sub,hz,zero_sub,neg_add_eq_sub,av_add,av_const] at ht
  rw [current_symm M G B j t (p+3) p]
  exact ht.trans (add_le_add (oppRow_group hM G B j p)
    (mul_le_mul_of_nonneg_right (mass_range hs p).2 (external_nonneg hM B)))

theorem current_le_contact {M : ℝ} (hM : 0<M) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) (p q : Fin 4) :
    current M G B j t p q≤contact M G B j p q := by
  apply av_mono hM
  intro i _
  apply av_mono hM
  exact fun v _=>mul_le_of_le_one_right (closedEdge_nonneg G i v) (Real.cos_le_one _)

theorem contact_current_error {M : ℝ} (hM : 0<M) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) (hs : shift (masses M B j)≤1/10^30) (p : Fin 4) :
    contact M G B j p (p+1)≤current M G B j t p (p+1)+2*total M B t 2 := by
  have he (i v : Fin n) : closedEdge G i v - closedEdge G i v*Real.cos (t i-t v)≤
      (t i)^2+(t v)^2 := by
    have hc := Real.one_sub_sq_div_two_le_cos (x:=t i-t v)
    have hh := mul_le_of_le_one_left (sub_nonneg.mpr (Real.cos_le_one (t i-t v)))
      (closedEdge_le_one G i v)
    nlinarith only [hh,hc,sq_nonneg (t i+t v)]
  have ha := av_mono hM (B:=group B j p)
    (f:=fun i=>av M (group B j (p+1)) (fun v=>closedEdge G i v-closedEdge G i v*Real.cos (t i-t v)))
    (g:=fun i=>av M (group B j (p+1)) (fun v=>(t i)^2+(t v)^2))
    (fun i _=>av_mono hM (fun v _=>he i v))
  simp only [av_sub,av_add,av_const,mul_av] at ha
  change contact M G B j p (p+1)-current M G B j t p (p+1)≤
    masses M B j (p+1)*mom M B j t 2 p + masses M B j p*mom M B j t 2 (p+1) at ha
  linarith only [ha,square_mom_adj hM B j t p,
    mul_le_mul_of_nonneg_right (mass_range hs (p+1)).2 (square_mom_nonneg hM B j t p),
    mul_le_mul_of_nonneg_right (mass_range hs p).2 (square_mom_nonneg hM B j t (p+1))]

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.current_step
