import EndpointAverage
import SecondMomentProjection

open scoped BigOperators
noncomputable section
namespace KuramotoCore.Round12.Endpoint
open FarGlobal
variable {n : ℕ}

theorem corr_eq (x y : ℝ) : corr x y =
    Real.sin (2*x)*Real.sin (2*y)*Q (Real.cos (x-y)) := by
  unfold corr wave Q
  rw [show 3*x-3*y=3*(x-y) by ring,Real.cos_three_mul,
      show 2*x-2*y=2*(x-y) by ring,Real.cos_two_mul]
  simp only [one_mul,zero_mul,sub_zero,Real.cos_zero]
  ring

theorem price_eq (x y : ℝ) :
    price (Real.cos (x-y)) (Real.cos (2*(x+y))) =
      p.weight x*P (Real.cos (y-x))+p.weight y*P (Real.cos (x-y))-2*corr x y := by
  have he : Real.cos (2*(x+y))-(2*Real.cos (x-y)^2-1) =
      -2*Real.sin (2*x)*Real.sin (2*y) := by
    rw [← Real.cos_two_mul,mul_add,mul_sub,Real.cos_add,Real.cos_sub]
    ring
  rw [corr_eq,show Real.cos (y-x)=Real.cos (x-y) from by
    rw [← Real.cos_neg (y-x),neg_sub]]
  unfold price
  rw [Data.Dz,he]
  unfold Data.weight p
  ring

def debit (α x y : ℝ) : ℝ := p.weight (x-α)*P (Real.cos (y-x))

theorem clipped_pair (α x y : ℝ) : p.shiftedClip α x y ≤
    debit α x y+debit α y x-2*corr (x-α) (y-α) := by
  unfold Data.shiftedClip
  refine (clip_le_price _ _ (Real.neg_one_le_cos _) (Real.cos_le_one _)
    (Real.neg_one_le_cos _) (Real.cos_le_one _)).trans (le_of_eq ?_)
  have hh := price_eq (x-α) (y-α)
  rw [show x-α-(y-α)=x-y by ring,show y-α-(x-α)=y-x by ring] at hh
  exact hh

def rate (θ : Phase n) : ℝ := 7139/10000*(n:ℝ)+
  6829/10000*Real.sqrt (orderNormSq θ)+305/10000*secondNorm θ

theorem row_bound (θ : Phase n) (x : ℝ) :
    ∑j,P (Real.cos (θ j-x)) ≤ rate θ := by
  have h1 := (abs_le.mp (QuarterOffsets.abs_cosOrder_sub_le θ x)).2
  have h2 := (abs_le.mp (QuarterOffsets.abs_cosOrder_sub_le (fun j=>2*θ j) (2*x))).1
  have hp (y : ℝ) : P (Real.cos (y-x))=7139/10000+6829/10000*Real.cos (y-x)-
      305/10000*Real.cos (2*y-2*x) := by
    rw [← mul_sub,Real.cos_two_mul]
    rfl
  simp only [hp,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold rate secondNorm
  unfold cosOrder at h1 h2
  linarith only [h1,h2]

theorem debit_bound {θ : Phase n} {α R : ℝ} (hg : Gauge θ α R) :
    ∑i,∑j,debit α (θ i) (θ j) ≤ (n:ℝ)*(1-R)/2*rate θ := by
  have he : (∑i,p.weight (θ i-α))=(n:ℝ)*(1-R)/2 := by
    rw [p.weight_sum hg]
    simp [p]
  rw [← he,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  unfold debit
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left (row_bound θ (θ i))
  simp only [Data.weight,p,one_mul,zero_add]
  exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by norm_num)

theorem clip_total {θ : Phase n} {α R : ℝ} (hg : Gauge θ α R) :
    ∑i,∑j,p.shiftedClip α (θ i) (θ j) ≤
      (n:ℝ)*(1-R)*(rate θ+1909/100000*((n:ℝ)*(1-R))) := by
  refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
    (fun j _ => clipped_pair α (θ i) (θ j)))).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  have hsym : (∑i,∑j,debit α (θ j) (θ i))=∑i,∑j,debit α (θ i) (θ j) :=
    Finset.sum_comm
  rw [hsym]
  linarith only [debit_bound hg,corr_bound hg]

end KuramotoCore.Round12.Endpoint
end

#print axioms KuramotoCore.Round12.Endpoint.clip_total
