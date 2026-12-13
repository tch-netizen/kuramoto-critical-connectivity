import WeakTangentDefs

namespace KuramotoCore.QuarterKernel.WeakTangent
open RootCriticalAliases RootAlgebraicIntervals RationalInterval

theorem d_box : 82528458/100000000≤d ∧ d≤82528459/100000000 := by
  unfold d criticalD
  constructor <;> linarith only [root_box.1,root_box.2]

theorem c_box : 17471541/100000000≤c ∧ c≤17471542/100000000 := by
  unfold c
  constructor <;> linarith only [d_box.1,d_box.2]

theorem w_box : 13982781/10000000≤w ∧ w≤13982782/10000000 := by
  have h := h25 _ root_box
  rw [e25_alias] at h
  exact widen h (by norm_num) (by norm_num)

theorem A_box : 10159263/10000000≤A ∧ A≤10159265/10000000 := by
  have ha := h50 _ root_box
  have hb := h52 _ root_box
  rw [e50_alias] at ha
  rw [e52_alias] at hb
  have hp := critical_weights.2.1
  unfold A
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem K0_box : 14006683/10000000≤K0 ∧ K0≤14006685/10000000 := by
  have hp : 0<w := by linarith only [w_box.1]
  have hh : 12495037/100000000≤c/w ∧ c/w≤12495043/100000000 := by
    rw [le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith only [c_box.1,c_box.2,w_box.1,w_box.2]
  change 14006683/10000000≤2*(d-c/w) ∧ 2*(d-c/w)≤14006685/10000000
  constructor <;> linarith only [d_box.1,d_box.2,hh.1,hh.2]

theorem K1_box : 2443007/10000000≤K1 ∧ K1≤2443008/10000000 := by
  change 2443007/10000000≤c*w ∧ c*w≤2443008/10000000
  apply mul_bounds c_box w_box <;> norm_num

theorem KC_box : 14062683/10000000≤KC ∧ KC≤14062685/10000000 := by
  change 14062683/10000000≤2*d-K1 ∧ 2*d-K1≤14062685/10000000
  constructor <;> linarith only [d_box.1,d_box.2,K1_box.1,K1_box.2]

theorem K2_box : 22117032/10000000≤K2 ∧ K2≤22117033/10000000 := by
  have hp : 0<d := by linarith only [d_box.1]
  change 22117032/10000000≤(1+d)/d ∧ (1+d)/d≤22117033/10000000
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [d_box.1,d_box.2]

theorem AKC_box : 14286647/10000000≤A*KC ∧ A*KC≤14286656/10000000 := by
  apply mul_bounds A_box KC_box <;> norm_num

theorem g1_box : 1184363/1000000≤g1 ∧ g1≤1184366/1000000 := by
  unfold g1
  constructor <;> linarith only [AKC_box.1,AKC_box.2,K1_box.1,K1_box.2]

theorem g1p_box : 1672965/1000000≤g1p ∧ g1p≤1672967/1000000 := by
  unfold g1p
  constructor <;> linarith only [AKC_box.1,AKC_box.2,K1_box.1,K1_box.2]

theorem G_box : 2585031/1000000≤G ∧ G≤2585035/1000000 := by
  unfold G g0
  constructor <;> linarith only [K0_box.1,K0_box.2,g1_box.1,g1_box.2]

theorem Gp_box : 3884668/1000000≤Gp ∧ Gp≤3884671/1000000 := by
  unfold Gp g2
  constructor <;> linarith only [K2_box.1,K2_box.2,g1p_box.1,g1p_box.2]

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.A_box
#print axioms KuramotoCore.QuarterKernel.WeakTangent.G_box
#print axioms KuramotoCore.QuarterKernel.WeakTangent.Gp_box
