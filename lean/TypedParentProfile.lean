import QuarterCenteredCoupling

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

noncomputable def parentSquare (A : Fin 4 → Type) [∀ l,Fintype (A l)]
    (q : (l : Fin 4) → A l → ℝ) (l : Fin 4) : ℝ := ∑ a,(q l a)^2

noncomputable def parentWeightedMean (A : Fin 4 → Type) [∀ l,Fintype (A l)]
    (ρ q : (l : Fin 4) → A l → ℝ) (l : Fin 4) : ℝ := ∑ a,ρ l a*q l a

noncomputable def parentCorrectedDiag (A : Fin 4 → Type) [∀ l,Fintype (A l)]
    (ρ q : (l : Fin 4) → A l → ℝ) (F : ℝ) (l : Fin 4) : ℝ :=
  (∑ a,ρ l a*(q l a)^2)-(parentWeightedMean A ρ q l)^2/F

noncomputable def parentCorrectedCross (A : Fin 4 → Type) [∀ l,Fintype (A l)]
    (V : (l : Fin 4) → A l → A (l+1) → ℝ) (ρ q : (l : Fin 4) → A l → ℝ)
    (F : ℝ) (l : Fin 4) : ℝ :=
  typedCrossMoment (V l) (q l) (q (l+1))-
    parentWeightedMean A ρ q l*parentWeightedMean A ρ q (l+1)/F

theorem typed_parent_corrected_constraints (A : Fin 4 → Type) [∀ l,Fintype (A l)]
    (V : (l : Fin 4) → A l → A (l+1) → ℝ) (ρ q : (l : Fin 4) → A l → ℝ)
    (F : ℝ) (d b : Fin 4 → ℝ) (hF : 0<F) (hd : ∀ l,0≤d l)
    (hW : ∀ l a c,V l a c≤1)
    (hrow : ∀ l a,(∑ c,V l a c)=ρ l a)
    (hcol : ∀ l c,(∑ a,V l a c)=ρ (l+1) c)
    (hflow : ∀ l,(∑ a,ρ l a)=F) (hzero : ∀ l,(∑ a,q l a)=0)
    (hlo : ∀ l a,d l≤ρ l a) (hhi : ∀ l a,ρ l a≤b l) :
    (∀ l,0≤parentSquare A q l) ∧
    (∀ l,d l*parentSquare A q l≤parentCorrectedDiag A ρ q F l) ∧
    (∀ l,parentCorrectedDiag A ρ q F l≤b l*parentSquare A q l) ∧
    (∀ l x y,0≤
      ((Fintype.card (A (l+1)) : ℝ)*parentSquare A q l-parentCorrectedDiag A ρ q F l)*x^2+
      2*parentCorrectedCross A V ρ q F l*x*y+
      ((Fintype.card (A l) : ℝ)*parentSquare A q (l+1)-parentCorrectedDiag A ρ q F (l+1))*y^2) := by
  have hdiag (l : Fin 4) := typed_corrected_energy_bounds (ρ l) (q l) F
    (parentWeightedMean A ρ q l) (d l) (b l) hF (hd l) (hflow l) rfl (hzero l) (hlo l) (hhi l)
  refine ⟨fun l => Finset.sum_nonneg (fun a _ => sq_nonneg _),fun l => (hdiag l).1,
    fun l => (hdiag l).2,?_⟩
  intro l x y
  have hh := typed_corrected_covariance_psd (V l) (q l) (q (l+1))
    (parentWeightedMean A ρ q l) (parentWeightedMean A ρ q (l+1)) F hF
    (hW l) (hzero (l+1)) x y
  have hl : typedLeftMoment (V l) (q l)=∑ a,ρ l a*(q l a)^2 := by
    unfold typedLeftMoment
    simp only [← Finset.sum_mul,hrow]
  have hr : typedRightMoment (V l) (q (l+1))=∑ c,ρ (l+1) c*(q (l+1) c)^2 := by
    unfold typedRightMoment
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,hcol]
  rw [hl,hr] at hh
  exact hh

theorem typed_corrected_projection_diag {A : Type} [Fintype A]
    (ρ q : A → ℝ) (H F : ℝ) (hH : (∑ a,ρ a*q a)=H) :
    (∑ a,q a*ρ a*(q a-H/F))=(∑ a,ρ a*(q a)^2)-H^2/F := by
  have hp (a : A) : q a*ρ a*(q a-H/F)=ρ a*(q a)^2-(H/F)*(ρ a*q a) := by ring
  simp_rw [hp,Finset.sum_sub_distrib,← Finset.mul_sum,hH]
  ring

theorem typed_corrected_projection_cross {A B : Type} [Fintype A] [Fintype B]
    (W : A → B → ℝ) (q : A → ℝ) (r : B → ℝ) (H K F : ℝ)
    (hH : (∑ a,q a*(∑ b,W a b))=H) :
    typedCrossMoment W q (fun b => r b-K/F)=typedCrossMoment W q r-H*K/F := by
  unfold typedCrossMoment
  have hp (a : A) (b : B) : W a b*q a*(r b-K/F)=W a b*q a*r b-(K/F)*(q a*W a b) := by ring
  simp_rw [hp,Finset.sum_sub_distrib,← Finset.mul_sum,hH]
  ring

theorem typed_weighted_to_ordinary {A : Type} [Fintype A] (ρ p : A → ℝ) (F : ℝ)
    (hF : F≠0) (hflow : (∑ a,ρ a)=F) (hp : (∑ a,ρ a*p a)=0) (a : A) :
    p a=(p a-finiteMean p)-(∑ b,ρ b*(p b-finiteMean p))/F := by
  have hh : (∑ b,ρ b*(p b-finiteMean p))= -finiteMean p*F := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp,hflow]
    ring
  rw [hh]
  field_simp
  ring

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.typed_parent_corrected_constraints
#print axioms KuramotoCore.QuarterRepair.typed_weighted_to_ordinary
