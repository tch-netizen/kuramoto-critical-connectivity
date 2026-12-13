import WeakTangentBalance
import WeakTangentGain

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.WeakTangent

/-- A common sine current up to error E forces a strictly negative linear
coefficient at every active group when the mass vector moves away from
the critical point. Group 2 retains an additional fixed negative term. -/
theorem cost_bound (m : Fin 4→ℝ) (J E : ℝ)
    (hm : shift m≤1/10^30) (hE : 0≤E) (hs : (∑i,m i)=3+d)
    (hflow : ∀i,m i*(1+2*d-m i)/2≤J+6*E ∧ J≤m i*m (i+1)+4*E)
    (i : Fin 4) : cost m i≤-(5/1000)*shift m+200*E-(if i=2 then 1 else 0) := by
  by_cases hi : i=2
  · subst i
    have he : cost m 2=baseCost m 2 := by
      unfold cost baseCost
      rw [show price m 2=basePrice 2 from rfl,show ell m 2=0 from rfl,zero_mul,sub_zero]
    rw [he,if_pos rfl]
    linarith only [(abs_le.mp (baseCost_lipschitz m 2)).2,baseCost_small,hm,hE]
  · rw [if_neg hi]
    have hc := adjusted_cost m i hi
    have ht := T_gain m J E hE hs hflow
    linarith only [hc,ht,mul_le_mul_of_nonneg_right hm (shift_nonneg m),shift_nonneg m]

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.cost_bound
