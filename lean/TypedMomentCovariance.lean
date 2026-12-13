import QuarterCenteringError
import QuarterMomentSDP

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

theorem typed_corrected_energy_bounds {A : Type} [Fintype A] (ρ u : A → ℝ)
    (F H d b : ℝ) (hF : 0<F) (hd : 0≤d)
    (hs : (∑ a,ρ a)=F) (hH : (∑ a,ρ a*u a)=H) (hu : (∑ a,u a)=0)
    (hlo : ∀ a,d≤ρ a) (hhi : ∀ a,ρ a≤b) :
    d*(∑ a,(u a)^2)≤(∑ a,ρ a*(u a)^2)-H^2/F ∧
      (∑ a,ρ a*(u a)^2)-H^2/F≤b*(∑ a,(u a)^2) := by
  have hw : (∑ a,ρ a*(u a-H/F)^2)=(∑ a,ρ a*(u a)^2)-H^2/F := by
    rw [weighted_shift_expansion ρ u F H (H/F) hs hH]
    field_simp
    ring
  have hc : (∑ a,(u a-H/F)^2)=(∑ a,(u a)^2)+(Fintype.card A : ℝ)*(H/F)^2 := by
    have hp (a : A) : (u a-H/F)^2=(u a)^2-2*(H/F)*u a+(H/F)^2 := by ring
    simp_rw [hp,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hu]
    simp
  have hm : d*(∑ a,(u a-H/F)^2)≤∑ a,ρ a*(u a-H/F)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (hlo a) (sq_nonneg _))
  rw [hw,hc] at hm
  have hn := mul_nonneg hd (mul_nonneg (Nat.cast_nonneg (Fintype.card A) : (0 : ℝ)≤_) (sq_nonneg (H/F)))
  have hupper : (∑ a,ρ a*(u a)^2)≤b*(∑ a,(u a)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (hhi a) (sq_nonneg _))
  have hdiv := div_nonneg (sq_nonneg H) hF.le
  constructor <;> nlinarith only [hm,hn,hupper,hdiv]

noncomputable def typedLeftMoment {A B : Type} [Fintype A] [Fintype B]
    (W : A → B → ℝ) (u : A → ℝ) : ℝ := ∑ a,∑ b,W a b*(u a)^2

noncomputable def typedRightMoment {A B : Type} [Fintype A] [Fintype B]
    (W : A → B → ℝ) (v : B → ℝ) : ℝ := ∑ a,∑ b,W a b*(v b)^2

noncomputable def typedCrossMoment {A B : Type} [Fintype A] [Fintype B]
    (W : A → B → ℝ) (u : A → ℝ) (v : B → ℝ) : ℝ := ∑ a,∑ b,W a b*u a*v b

theorem typed_matrix_square_expansion {A B : Type} [Fintype A] [Fintype B]
    (W : A → B → ℝ) (u : A → ℝ) (v : B → ℝ) (x y : ℝ) :
    (∑ a,∑ b,W a b*(x*u a+y*v b)^2)=
      typedLeftMoment W u*x^2+2*typedCrossMoment W u v*x*y+typedRightMoment W v*y^2 := by
  unfold typedLeftMoment typedCrossMoment typedRightMoment
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _ha
  apply Finset.sum_congr rfl
  intro b _hb
  ring

/-- The finite complement Gram identity retains the covariance correction;
no degree regularity or uncorrected covariance cap is imposed. -/
theorem typed_corrected_covariance_psd {A B : Type} [Fintype A] [Fintype B]
    (W : A → B → ℝ) (u : A → ℝ) (v : B → ℝ) (H K F : ℝ)
    (hF : 0<F) (hW : ∀ a b,W a b≤1) (hv : (∑ b,v b)=0) (x y : ℝ) :
    0≤((Fintype.card B : ℝ)*(∑ a,(u a)^2)-(typedLeftMoment W u-H^2/F))*x^2+
      2*(typedCrossMoment W u v-H*K/F)*x*y+
      ((Fintype.card A : ℝ)*(∑ b,(v b)^2)-(typedRightMoment W v-K^2/F))*y^2 := by
  have hl : typedLeftMoment (fun a b => 1-W a b) u=
      (Fintype.card B : ℝ)*(∑ a,(u a)^2)-typedLeftMoment W u := by
    unfold typedLeftMoment
    simp only [sub_mul,one_mul,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  have hr : typedRightMoment (fun a b => 1-W a b) v=
      (Fintype.card A : ℝ)*(∑ b,(v b)^2)-typedRightMoment W v := by
    unfold typedRightMoment
    simp only [sub_mul,one_mul,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
  have hc : typedCrossMoment (fun a b => 1-W a b) u v= -typedCrossMoment W u v := by
    unfold typedCrossMoment
    have hp (a : A) (b : B) : (1-W a b)*u a*v b=u a*v b-W a b*u a*v b := by ring
    simp_rw [hp,Finset.sum_sub_distrib,← Finset.mul_sum,hv,mul_zero,Finset.sum_const_zero]
    ring
  have hbase : 0≤∑ a,∑ b,(1-W a b)*(x*u a+(-y)*v b)^2 :=
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
      mul_nonneg (sub_nonneg.mpr (hW a b)) (sq_nonneg _)))
  rw [typed_matrix_square_expansion,hl,hr,hc] at hbase
  have hcor := div_nonneg (sq_nonneg (H*x-K*y)) hF.le
  have he :
      ((Fintype.card B : ℝ)*(∑ a,(u a)^2)-(typedLeftMoment W u-H^2/F))*x^2+
        2*(typedCrossMoment W u v-H*K/F)*x*y+
        ((Fintype.card A : ℝ)*(∑ b,(v b)^2)-(typedRightMoment W v-K^2/F))*y^2=
      ((Fintype.card B : ℝ)*(∑ a,(u a)^2)-typedLeftMoment W u)*x^2+
        2*(-typedCrossMoment W u v)*x*(-y)+
        ((Fintype.card A : ℝ)*(∑ b,(v b)^2)-typedRightMoment W v)*(-y)^2+(H*x-K*y)^2/F := by ring
  rw [he]
  exact add_nonneg hbase hcor

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.typed_corrected_energy_bounds
#print axioms KuramotoCore.QuarterRepair.typed_corrected_covariance_psd
