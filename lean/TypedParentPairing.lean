import TypedParentProfile

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open QuarterKernel

theorem typedCrossMoment_transpose {A B : Type} [Fintype A] [Fintype B]
    (W : A → B → ℝ) (u : A → ℝ) (v : B → ℝ) :
    typedCrossMoment (fun b a => W a b) v u=typedCrossMoment W u v := by
  unfold typedCrossMoment
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _ha
  apply Finset.sum_congr rfl
  intro b _hb
  ring

theorem corrected_block_pairing {A B : Type} [Fintype A] [Fintype B]
    (W : A → B → ℝ) (ρ : A → ℝ) (σ : B → ℝ) (q : A → ℝ) (r : B → ℝ)
    (H K F x y : ℝ)
    (hrow : ∀ a,(∑ b,W a b)=ρ a) (hcol : ∀ b,(∑ a,W a b)=σ b)
    (hH : (∑ a,ρ a*q a)=H) (hK : (∑ b,σ b*r b)=K) :
    (∑ a,∑ b,W a b*((q a-H/F)-(r b-K/F))*(x*q a-y*r b))=
      x*((∑ a,ρ a*(q a)^2)-H^2/F)+y*((∑ b,σ b*(r b)^2)-K^2/F)-
        (x+y)*(typedCrossMoment W q r-H*K/F) := by
  have hdiag0 : (∑ a,∑ b,W a b*q a*(q a-H/F))=(∑ a,ρ a*(q a)^2)-H^2/F := by
    have he : (∑ a,∑ b,W a b*q a*(q a-H/F))=∑ a,q a*ρ a*(q a-H/F) := by
      simp only [← Finset.sum_mul,hrow]
      apply Finset.sum_congr rfl
      intro a _ha
      ring
    rw [he]
    exact typed_corrected_projection_diag ρ q H F hH
  have hdiag1 : (∑ a,∑ b,W a b*r b*(r b-K/F))=(∑ b,σ b*(r b)^2)-K^2/F := by
    rw [Finset.sum_comm]
    have he : (∑ b,∑ a,W a b*r b*(r b-K/F))=∑ b,r b*σ b*(r b-K/F) := by
      simp only [← Finset.sum_mul,hcol]
      apply Finset.sum_congr rfl
      intro b _hb
      ring
    rw [he]
    exact typed_corrected_projection_diag σ r K F hK
  have hH' : (∑ a,q a*(∑ b,W a b))=H := by
    simp only [hrow]
    simpa only [mul_comm] using hH
  have hK' : (∑ b,r b*(∑ a,W a b))=K := by
    simp only [hcol]
    simpa only [mul_comm] using hK
  have hc0 := typed_corrected_projection_cross W q r H K F hH'
  have hc1 := typed_corrected_projection_cross (fun b a => W a b) r q K H F hK'
  rw [typedCrossMoment_transpose W (fun a => q a-H/F) r,
    typedCrossMoment_transpose W q r] at hc1
  have hp (a : A) (b : B) :
      W a b*((q a-H/F)-(r b-K/F))*(x*q a-y*r b)=
      x*(W a b*q a*(q a-H/F))+y*(W a b*r b*(r b-K/F))-
      x*(W a b*q a*(r b-K/F))-y*(W a b*(q a-H/F)*r b) := by ring
  simp_rw [hp,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  change x*(∑ a,∑ b,W a b*q a*(q a-H/F))+y*(∑ a,∑ b,W a b*r b*(r b-K/F))-
    x*typedCrossMoment W q (fun b => r b-K/F)-y*typedCrossMoment W (fun a => q a-H/F) r=_
  rw [hdiag0,hdiag1,hc0,hc1]
  ring

noncomputable def parentLinearPairing (A : Fin 4 → Type) [∀ l,Fintype (A l)]
    (V : (l : Fin 4) → A l → A (l+1) → ℝ) (p q : (l : Fin 4) → A l → ℝ)
    (s r : Fin 4 → ℝ) : ℝ :=
  ∑ l,∑ a,∑ b,V l a b*(p l a-p (l+1) b)*(s l-s (l+1))*(r l*q l a-r (l+1)*q (l+1) b)

theorem parent_pairing_scalar_reduction (A : Fin 4 → Type) [∀ l,Fintype (A l)]
    (V : (l : Fin 4) → A l → A (l+1) → ℝ) (ρ q : (l : Fin 4) → A l → ℝ)
    (F : ℝ) (s r : Fin 4 → ℝ)
    (hrow : ∀ l a,(∑ b,V l a b)=ρ l a)
    (hcol : ∀ l b,(∑ a,V l a b)=ρ (l+1) b) :
    parentLinearPairing A V (fun l a => q l a-parentWeightedMean A ρ q l/F) q s r=
      ∑ l,(s l-s (l+1))*(r l*parentCorrectedDiag A ρ q F l+
        r (l+1)*parentCorrectedDiag A ρ q F (l+1)-
        (r l+r (l+1))*parentCorrectedCross A V ρ q F l) := by
  unfold parentLinearPairing
  apply Finset.sum_congr rfl
  intro l _hl
  have hp (a : A l) (b : A (l+1)) :
      V l a b*((q l a-parentWeightedMean A ρ q l/F)-(q (l+1) b-parentWeightedMean A ρ q (l+1)/F))*
        (s l-s (l+1))*(r l*q l a-r (l+1)*q (l+1) b)=
      (s l-s (l+1))*(V l a b*((q l a-parentWeightedMean A ρ q l/F)-
        (q (l+1) b-parentWeightedMean A ρ q (l+1)/F))*(r l*q l a-r (l+1)*q (l+1) b)) := by ring
  simp_rw [hp,← Finset.mul_sum]
  exact congrArg (fun z : ℝ => (s l-s (l+1))*z)
    (corrected_block_pairing (V l) (ρ l) (ρ (l+1)) (q l) (q (l+1))
      (parentWeightedMean A ρ q l) (parentWeightedMean A ρ q (l+1)) F
      (r l) (r (l+1)) (hrow l) (hcol l) rfl rfl)

theorem four_pairing_cosine (Z C r : Fin 4 → ℝ) :
    (∑ l,(QuarterSupport.quarterCos l-QuarterSupport.quarterCos (l+1))*
      (r l*Z l+r (l+1)*Z (l+1)-(r l+r (l+1))*C l))=
      ∑ l,cosineMoment Z C l*r l := by
  simp only [fin4_quotient_sum]
  change (1-0)*(r 0*Z 0+r 1*Z 1-(r 0+r 1)*C 0)+
    (0-(-1))*(r 1*Z 1+r 2*Z 2-(r 1+r 2)*C 1)+
    ((-1)-0)*(r 2*Z 2+r 3*Z 3-(r 2+r 3)*C 2)+
    (0-1)*(r 3*Z 3+r 0*Z 0-(r 3+r 0)*C 3)=
    (-C 0+C 3)*r 0+(2*Z 1-C 0-C 1)*r 1+(-C 1+C 2)*r 2+(-2*Z 3+C 3+C 2)*r 3
  ring

theorem four_pairing_sine (Z C r : Fin 4 → ℝ) :
    (∑ l,(QuarterSupport.quarterSin l-QuarterSupport.quarterSin (l+1))*
      (r l*Z l+r (l+1)*Z (l+1)-(r l+r (l+1))*C l))=
      ∑ l,sineMoment Z C l*r l := by
  simp only [fin4_quotient_sum]
  change (0-1)*(r 0*Z 0+r 1*Z 1-(r 0+r 1)*C 0)+
    (1-0)*(r 1*Z 1+r 2*Z 2-(r 1+r 2)*C 1)+
    (0-(-1))*(r 2*Z 2+r 3*Z 3-(r 2+r 3)*C 2)+
    ((-1)-0)*(r 3*Z 3+r 0*Z 0-(r 3+r 0)*C 3)=
    (-2*Z 0+C 0+C 3)*r 0+(C 0-C 1)*r 1+(2*Z 2-C 1-C 2)*r 2+(C 3-C 2)*r 3
  ring

theorem parent_cosine_pairing (A : Fin 4 → Type) [∀ l,Fintype (A l)]
    (V : (l : Fin 4) → A l → A (l+1) → ℝ) (ρ q : (l : Fin 4) → A l → ℝ)
    (F : ℝ) (r : Fin 4 → ℝ)
    (hrow : ∀ l a,(∑ b,V l a b)=ρ l a)
    (hcol : ∀ l b,(∑ a,V l a b)=ρ (l+1) b) :
    parentLinearPairing A V (fun l a => q l a-parentWeightedMean A ρ q l/F) q
      QuarterSupport.quarterCos r=
      ∑ l,cosineMoment (parentCorrectedDiag A ρ q F) (parentCorrectedCross A V ρ q F) l*r l := by
  rw [parent_pairing_scalar_reduction A V ρ q F _ r hrow hcol,four_pairing_cosine]

theorem parent_sine_pairing (A : Fin 4 → Type) [∀ l,Fintype (A l)]
    (V : (l : Fin 4) → A l → A (l+1) → ℝ) (ρ q : (l : Fin 4) → A l → ℝ)
    (F : ℝ) (r : Fin 4 → ℝ)
    (hrow : ∀ l a,(∑ b,V l a b)=ρ l a)
    (hcol : ∀ l b,(∑ a,V l a b)=ρ (l+1) b) :
    parentLinearPairing A V (fun l a => q l a-parentWeightedMean A ρ q l/F) q
      QuarterSupport.quarterSin r=
      ∑ l,sineMoment (parentCorrectedDiag A ρ q F) (parentCorrectedCross A V ρ q F) l*r l := by
  rw [parent_pairing_scalar_reduction A V ρ q F _ r hrow hcol,four_pairing_sine]

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.parent_cosine_pairing
#print axioms KuramotoCore.QuarterRepair.parent_sine_pairing
