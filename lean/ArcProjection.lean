import ArcCaps
import ArcGauge
import QuarterMassBounds
import SecondMomentProjection

open scoped BigOperators
noncomputable section
namespace KuramotoCore.Round12.Arc
open QuarterOffsets
variable {n : ℕ}

theorem frame_trig (i : Fin 4) (V : Point) :
    FCos i V=FCos 0 V*C i+FSin 0 V*S i ∧
    FSin i V=FSin 0 V*C i-FCos 0 V*S i := by
  obtain ⟨j,u,x⟩ := V
  fin_cases i <;> fin_cases j
  · change (1:ℝ)*u-(0:ℝ)*x=((1:ℝ)*u-(0:ℝ)*x)*(1:ℝ)+((0:ℝ)*u+(1:ℝ)*x)*(0:ℝ) ∧ (0:ℝ)*u+(1:ℝ)*x=((0:ℝ)*u+(1:ℝ)*x)*(1:ℝ)-((1:ℝ)*u-(0:ℝ)*x)*(0:ℝ)
    norm_num
  · change 0*u-1*x=(0*u-1*x)*(1:ℝ)+(1*u+0*x)*(0:ℝ) ∧ 1*u+0*x=(1*u+0*x)*(1:ℝ)-(0*u-1*x)*(0:ℝ)
    norm_num
  · change (-1)*u-0*x=((-1)*u-0*x)*(1:ℝ)+(0*u+(-1)*x)*(0:ℝ) ∧ 0*u+(-1)*x=(0*u+(-1)*x)*(1:ℝ)-((-1)*u-0*x)*(0:ℝ)
    norm_num
  · change 0*u-(-1)*x=(0*u-(-1)*x)*(1:ℝ)+((-1)*u+0*x)*(0:ℝ) ∧ (-1)*u+0*x=((-1)*u+0*x)*(1:ℝ)-(0*u-(-1)*x)*(0:ℝ)
    norm_num
  · change 0*u-(-1)*x=((1:ℝ)*u-(0:ℝ)*x)*0+((0:ℝ)*u+(1:ℝ)*x)*1 ∧ (-1)*u+0*x=((0:ℝ)*u+(1:ℝ)*x)*0-((1:ℝ)*u-(0:ℝ)*x)*1
    norm_num
  · change (1:ℝ)*u-(0:ℝ)*x=(0*u-1*x)*0+(1*u+0*x)*1 ∧ (0:ℝ)*u+(1:ℝ)*x=(1*u+0*x)*0-(0*u-1*x)*1
    norm_num
  · change 0*u-1*x=((-1)*u-0*x)*0+(0*u+(-1)*x)*1 ∧ 1*u+0*x=(0*u+(-1)*x)*0-((-1)*u-0*x)*1
    norm_num
  · change (-1)*u-0*x=(0*u-(-1)*x)*0+((-1)*u+0*x)*1 ∧ 0*u+(-1)*x=((-1)*u+0*x)*0-(0*u-(-1)*x)*1
    norm_num
  · change (-1)*u-0*x=((1:ℝ)*u-(0:ℝ)*x)*(-1)+((0:ℝ)*u+(1:ℝ)*x)*0 ∧ 0*u+(-1)*x=((0:ℝ)*u+(1:ℝ)*x)*(-1)-((1:ℝ)*u-(0:ℝ)*x)*0
    norm_num
  · change 0*u-(-1)*x=(0*u-1*x)*(-1)+(1*u+0*x)*0 ∧ (-1)*u+0*x=(1*u+0*x)*(-1)-(0*u-1*x)*0
    norm_num
  · change (1:ℝ)*u-(0:ℝ)*x=((-1)*u-0*x)*(-1)+(0*u+(-1)*x)*0 ∧ (0:ℝ)*u+(1:ℝ)*x=(0*u+(-1)*x)*(-1)-((-1)*u-0*x)*0
    norm_num
  · change 0*u-1*x=(0*u-(-1)*x)*(-1)+((-1)*u+0*x)*0 ∧ 1*u+0*x=((-1)*u+0*x)*(-1)-(0*u-(-1)*x)*0
    norm_num
  · change 0*u-1*x=((1:ℝ)*u-(0:ℝ)*x)*0+((0:ℝ)*u+(1:ℝ)*x)*(-1) ∧ 1*u+0*x=((0:ℝ)*u+(1:ℝ)*x)*0-((1:ℝ)*u-(0:ℝ)*x)*(-1)
    norm_num
  · change (-1)*u-0*x=(0*u-1*x)*0+(1*u+0*x)*(-1) ∧ 0*u+(-1)*x=(1*u+0*x)*0-(0*u-1*x)*(-1)
    norm_num
  · change 0*u-(-1)*x=((-1)*u-0*x)*0+(0*u+(-1)*x)*(-1) ∧ (-1)*u+0*x=(0*u+(-1)*x)*0-((-1)*u-0*x)*(-1)
    norm_num
  · change (1:ℝ)*u-(0:ℝ)*x=(0*u-(-1)*x)*0+((-1)*u+0*x)*(-1) ∧ (0:ℝ)*u+(1:ℝ)*x=((-1)*u+0*x)*0-(0*u-(-1)*x)*(-1)
    norm_num

theorem shift_trig {θ : Phase n} {P : Fin n → Point} {α : ℝ}
    (hθ : ∀i,Real.cos (θ i-α)=FCos 0 (P i) ∧ Real.sin (θ i-α)=FSin 0 (P i))
    (i : Fin 4) (j : Fin n) :
    Real.cos (θ j-(α+QuarterSupport.angle i))=FCos i (P j) ∧
    Real.sin (θ j-(α+QuarterSupport.angle i))=FSin i (P j) := by
  rw [← sub_sub,Real.cos_sub,Real.sin_sub (θ j-α) (QuarterSupport.angle i),(hθ j).1,(hθ j).2,
    (QuarterSupport.angle_trig i).1,(QuarterSupport.angle_trig i).2]
  exact ⟨(frame_trig i (P j)).1.symm,(frame_trig i (P j)).2.symm⟩

theorem linear_projection {a b x y r : ℝ} (ha : 9≤a) (hr : 0≤r)
    (hxy : x^2+y^2≤r^2) : a*x-2*b*y≤(a+2*b^2/9)*r := by
  have hh : 0≤a := by linarith
  have he : a^2+4*b^2≤(a+2*b^2/9)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg b),sq_nonneg (b^2)]
  have hl : (a*x-2*b*y)^2≤((a+2*b^2/9)*r)^2 := by
    linarith only [sq_nonneg (a*y+2*b*x),mul_le_mul_of_nonneg_right he (sq_nonneg r),
      mul_le_mul_of_nonneg_left hxy (by positivity : 0≤a^2+4*b^2)]
  exact le_of_sq_le_sq hl (by positivity)

theorem projected_row (θ : Phase n) (β : ℝ) (V : Point) (hA : 9≤V.ap)
    {q1 : ℝ} (h1 : Real.sqrt (orderNormSq θ)≤q1*(n:ℝ)) :
    V.ap*(∑j,Real.cos (θ j-β))-2*V.b*(∑j,Real.sin (θ j-β)) ≤
      (V.ap+2*V.b^2/9)*(q1*(n:ℝ)) := by
  obtain ⟨hr,hs⟩ := Real.sqrt_le_iff.mp h1
  apply linear_projection hA hr
  change orderNormSq (fun j=>θ j-β)≤_
  rw [orderNormSq_sub_const]
  exact hs

theorem projection_cost (hn : 0<n) {θ : Phase n} {P : Fin n → Point} {α : ℝ}
    (hP : ∀i,(P i).Valid)
    (hθ : ∀i,Real.cos (θ i-α)=FCos 0 (P i) ∧ Real.sin (θ i-α)=FSin 0 (P i))
    {μ q1 q2 v : ℝ} (hc : Caps μ q1 q2 v)
    (h1 : Real.sqrt (orderNormSq θ)≤q1*(n:ℝ)) (h2 : secondNorm θ≤q2*(n:ℝ))
    (i : Fin n) : measure (fun j=>F μ (P i) (P j))≤(P i).cost μ q1 q2 := by
  let β := α+QuarterSupport.angle (P i).i
  have ht := shift_trig hθ (P i).i
  have hp := cost_bound hc (P i) (hP i)
  have hx := projected_row θ β (P i) hp.2.1 h1
  have hy : (∑j,Real.cos (2*θ j-2*β))≤q2*(n:ℝ) :=
    (abs_le.mp (abs_cosOrder_sub_le (fun j=>2*θ j) (2*β))).2.trans h2
  have hf (j : Fin n) : F μ (P i) (P j)=
      ((P i).Q+2*c+3*rho)/4-μ*p+(P i).ap*Real.cos (θ j-β)/2-
      (P i).b*Real.sin (θ j-β)+(P i).am*Real.cos (2*θ j-2*β)/4 := by
    rw [← mul_sub,Real.cos_two_mul]
    dsimp only [β]
    rw [(ht j).1,(ht j).2]
    rfl
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hz := mul_le_mul_of_nonneg_left hy (by linarith only [hp.2.2] : 0≤(P i).am)
  simp only [measure,Quartic.av,hf,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_div,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_div_assoc,div_le_iff₀ hn']
  unfold Point.cost p c rho
  linarith only [hx,hz]

end KuramotoCore.Round12.Arc
end

#print axioms KuramotoCore.Round12.Arc.projection_cost
