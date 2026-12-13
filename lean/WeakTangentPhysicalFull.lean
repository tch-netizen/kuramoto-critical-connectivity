import WeakTangentPhysicalGains
import WeakTangentPhysicalMissing
import WeakTangentMissing

open scoped BigOperators

noncomputable section

namespace KuramotoCore.QuarterKernel.WeakTangent

theorem missing_edge_le (m : Fin 4→ℝ) (hm : shift m ≤ 1/10^30)
    (i : Fin 4) (b x y : ℝ) (hb : b ≤ 1/10^30) (hx : |x|≤b) (hy : |y|≤b) :
    -edgePoly m i x y+1/10*missingDebt i x y ≤
      price m i*x^2+price m (i+1)*y^2+130000*(shift m)^2*(x^2+y^2)+
      160000*(x^4+y^4) := by
  have h := missing_price m hm i x y
  have hc := (neg_le_abs _).trans (missing_cubic i b x y hb hx hy)
  unfold missingQuadratic at h
  unfold edgePoly
  linarith only [h,hc]

def arrival (m V U : Fin 4 → ℝ) (i : Fin 4) :=
  (-2*gL i+ell m i)*m (i+3)*V i - pureCube i*m (i+3)*U i

theorem group_decomposition (m S V U : Fin 4 → ℝ) (i : Fin 4) :
    a i*(m i*V i-S i^2)+edgeFull m S V U i+price m i*D m i*V i =
      cost m i*V i - a i*S i^2 + 2*(gR i+gL (i+1))*S i*S (i+1) +
      pureCube i*U i*(m (i+1)-m (i+3)) +
      (mix21 i*V i*S (i+1)+mix12 i*S i*V (i+1)) +
      arrival m V U (i+1) - arrival m V U i := by
  unfold edgeFull cost arrival
  rw [show i+1+3=i by rw [add_assoc,show (1:Fin 4)+3=0 by decide,add_zero]]
  ring

theorem sum_cross (S : Fin 4 → ℝ) :
    (∑i,2*(gR i+gL (i+1))*S i*S (i+1)) = 2*(G*S 0+Gp*S 2)*(S 1+S 3) := by
  rw [total_four]
  change 2*(g0+g1)*S 0*S 1 + 2*(g1p+g2)*S 1*S 2 +
      2*(g2+g1p)*S 2*S 3 + 2*(g1+g0)*S 3*S 0 = _
  unfold G Gp
  ring

theorem sum_pure (m U : Fin 4 → ℝ) :
    (∑i,pureCube i*U i*(m (i+1)-m (i+3))) = pureCube 0*U 0*(m 1-m 3) := by
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (by
    intro i _ hi
    rw [pureCube_zero hi,zero_mul,zero_mul])]
  rfl

theorem local_complete_le (m S V U : Fin 4 → ℝ) (b : ℝ)
    (hb : 0≤b) (hs : (∑i,S i)=0) (hv : ∀i,0≤V i) (hu : ∀i,|U i|≤b*V i) :
    (∑i,(a i*(m i*V i-S i^2)+edgeFull m S V U i+price m i*D m i*V i)) ≤
      (∑i,cost m i*V i) - 3/2*(∑i,S i^2) +
      220*shift m*b*(∑i,V i)+1800*(∑i,V i)^2 := by
  simp only [group_decomposition,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    sum_cross,sum_pure,total_shift_one]
  have ht := mixed_gain S V hv
  rw [Finset.sum_add_distrib] at ht
  linarith only [mean_gain S hs,ht,center_pure_gain m V U b hb hv hu]

end KuramotoCore.QuarterKernel.WeakTangent

end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.missing_edge_le
#print axioms KuramotoCore.QuarterKernel.WeakTangent.local_complete_le
