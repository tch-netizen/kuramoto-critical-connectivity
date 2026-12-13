import WeakTangentPrices

open scoped BigOperators
noncomputable section
namespace KuramotoCore.QuarterKernel.WeakTangent
open RationalInterval

def H0 : ℝ := w^2*(a 0+2*g0)-4*g1-a 1+price1
def H2 : ℝ := w^2*(2*g0-price0)-4*g1p-a 1+price1

theorem w2_box : 1955181/1000000≤w^2 ∧ w^2≤1955183/1000000 := by
  rw [sq]
  apply mul_bounds w_box w_box <;> norm_num

theorem H0_box : 10415/1000≤H0 ∧ H0≤10416/1000 := by
  have hx : 6779133/1000000≤a 0+2*g0 ∧ a 0+2*g0≤6779137/1000000 := by
    unfold g0
    constructor <;> linarith only [a0_box.1,a0_box.2,K0_box.1,K0_box.2]
  have hp : 132543/10000≤w^2*(a 0+2*g0) ∧ w^2*(a 0+2*g0)≤132546/10000 := by
    apply mul_bounds w2_box hx <;> norm_num
  unfold H0
  constructor <;> linarith only [hp.1,hp.2,g1_box.1,g1_box.2,a1_box.1,a1_box.2,
    price1_box.1,price1_box.2]

theorem H2_box : -8409/1000≤H2 ∧ H2≤-8407/1000 := by
  have hx : -1848729/1000000≤2*g0-price0 ∧ 2*g0-price0≤-1848722/1000000 := by
    unfold g0
    constructor <;> linarith only [price0_box.1,price0_box.2,K0_box.1,K0_box.2]
  have hp : -36147/10000≤w^2*(2*g0-price0) ∧ w^2*(2*g0-price0)≤-36145/10000 := by
    apply mul_bounds w2_box hx <;> norm_num
  unfold H2
  constructor <;> linarith only [hp.1,hp.2,g1p_box.1,g1p_box.2,a1_box.1,a1_box.2,
    price1_box.1,price1_box.2]

theorem delta_sum (m : Fin 4→ℝ) (hs : (∑i,m i)=3+d) :
    delta m 0+delta m 1+delta m 2+delta m 3=0 := by
  have hh := hs
  simp only [Fin.sum_univ_succ] at hh
  change m 0+(m 1+(m 2+(m 3+0)))=3+d at hh
  change m 0-1+(m 1-1)+(m 2-d)+(m 3-1)=0
  linarith only [hh]

theorem baseCost_linear (m : Fin 4→ℝ) (i : Fin 4) (hi : i≠2) :
    baseCost m i=a i*delta m i-2*(gR i*delta m (i+1)+gL i*delta m (i+3))-
      basePrice i*delta m (i+2) := by
  have he : baseCost m i-baseCost mStar i =
      a i*delta m i-2*(gR i*delta m (i+1)+gL i*delta m (i+3))-basePrice i*delta m (i+2) := by
    unfold baseCost D delta
    ring
  simpa only [baseCost_critical i hi,sub_zero] using he

theorem T_identity (m : Fin 4→ℝ) (hs : (∑i,m i)=3+d) :
    (w^2+2)*T m=H0*delta m 0+H2*delta m 2 := by
  have h0 : baseCost m 0=a 0*delta m 0-2*(g0*delta m 1+g0*delta m 3)-
      price0*delta m 2 := baseCost_linear m 0 (by decide)
  have h1 : baseCost m 1=a 1*delta m 1-2*(g1p*delta m 2+g1*delta m 0)-
      price1*delta m 3 := baseCost_linear m 1 (by decide)
  have h3 : baseCost m 3=a 3*delta m 3-2*(g1*delta m 0+g1p*delta m 2)-
      price1*delta m 1 := baseCost_linear m 3 (by decide)
  have hm : delta m 3= -delta m 0-delta m 1-delta m 2 := by
    linarith only [delta_sum m hs]
  have hw : 0<w^2+2 := by positivity
  unfold T H0 H2
  rw [mul_div_cancel₀ _ (ne_of_gt hw),h0,h1,h3,a3_eq,hm]
  ring

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.H0_box
#print axioms KuramotoCore.QuarterKernel.WeakTangent.H2_box
#print axioms KuramotoCore.QuarterKernel.WeakTangent.T_identity
