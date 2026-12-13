import PhysicalDualEnvelope
import PrincipalHarmonicDirection

noncomputable section

namespace KuramotoCore.Round12.Quadrupole

open Projective PhysicalDual

variable {n : ℕ}

def axis (θ : Phase n) (φ : ℝ) : Phase n := fun i => Real.cos (θ i-φ)

theorem axis_force_trial (x y : ℝ) :
    Real.cos (x-y)*(Real.cos x-Real.cos y)^2+
      (Real.cos x*Real.sin x-Real.cos y*Real.sin y)*Real.sin (x-y)=
      2*((1-Real.cos (x-y))*(Real.cos x*Real.cos y)) := by
  have h₁ : Real.cos (x-y)*Real.cos x+Real.sin (x-y)*Real.sin x=Real.cos y := by
    rw [← Real.cos_sub,show x-y-x= -y by ring,Real.cos_neg]
  have h₂ : Real.cos (x-y)*Real.cos y-Real.sin (x-y)*Real.sin y=Real.cos x := by
    rw [← Real.cos_add,show x-y+y=x by ring]
  linear_combination Real.cos x*h₁ + Real.cos y*h₂

theorem axis_complement_pair (x y : ℝ) :
    2*((Real.cos (x-y)-1)*(Real.cos x*Real.cos y)) =
      2*(Real.cos x)^2+2*(Real.cos y)^2-
      (Real.cos x+Real.cos y)^2-Real.sin (x-y)^2 := by
  have h : Real.sin (x-y)^2 =
      Real.cos x^2+Real.cos y^2-2*Real.cos (x-y)*(Real.cos x*Real.cos y) := by
    rw [Real.sin_sub,Real.cos_sub]
    linear_combination (Real.cos y)^2*Real.sin_sq_add_cos_sq x +
      (Real.cos x)^2*Real.sin_sq_add_cos_sq y
  linarith only [h]

theorem localMinimum_axis_identity (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (φ : ℝ) :
    (∑i,∑j,closedEdge G i j*((1-Real.cos (θ i-θ j))*(axis θ φ i*axis θ φ j)))=
      hessianForm G θ (axis θ φ) := by
  let f : Phase n := fun i => axis θ φ i*Real.sin (θ i-φ)
  have ht (i j : Fin n) :
      2*(closedEdge G i j*((1-Real.cos (θ i-θ j))*(axis θ φ i*axis θ φ j))) =
        closedEdge G i j*(Real.cos (θ i-θ j)*(axis θ φ i-axis θ φ j)^2)+
        closedEdge G i j*((f i-f j)*Real.sin (θ i-θ j)) := by
    have hw := axis_force_trial (θ i-φ) (θ j-φ)
    rw [show θ i-φ-(θ j-φ)=θ i-θ j by ring] at hw
    dsimp only [axis,f]
    linear_combination -closedEdge G i j * hw
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ =>
    Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => ht i j))
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,
    closed_force_cancellation G h,closed_trial_sum] at hs
  linarith only [hs]

theorem complete_axis_sum (θ v : Phase n) :
    (∑i,∑j,(1-Real.cos (θ i-θ j))*(v i*v j))=
     (∑i,v i)^2-weightedOrderNormSq θ v := by
  have he (i j : Fin n) : (1-Real.cos (θ i-θ j))*(v i*v j)=
      v i*v j-(v i*Real.cos (θ i))*(v j*Real.cos (θ j))-
      (v i*Real.sin (θ i))*(v j*Real.sin (θ j)) := by
    rw [Real.cos_sub]
    ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
    weightedOrderNormSq]
  ring

theorem axis_order_le (θ : Phase n) (φ : ℝ) :
    (∑i,axis θ φ i)^2≤orderNormSq θ := by
  change cosOrder (fun i => θ i-φ)^2≤_
  rw [PrincipalHarmonic.cosOrder_sub]
  unfold orderNormSq
  have hw : (cosOrder θ*Real.cos φ + sinOrder θ*Real.sin φ)^2 +
      (sinOrder θ*Real.cos φ - cosOrder θ*Real.sin φ)^2 = cosOrder θ^2+sinOrder θ^2 := by
    linear_combination (cosOrder θ^2+sinOrder θ^2)*Real.sin_sq_add_cos_sq φ
  linarith only [hw,sq_nonneg (sinOrder θ*Real.cos φ-cosOrder θ*Real.sin φ)]

end KuramotoCore.Round12.Quadrupole
end

#print axioms KuramotoCore.Round12.Quadrupole.localMinimum_axis_identity
