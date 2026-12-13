import SmallArcKernelEval

noncomputable section
namespace KuramotoCore.Round12.SmallArc.Model
open SmallSign Arc

variable (a : Model) (i j : Tag) {x y : ℝ}

set_option maxHeartbeats 1200000

theorem commonTerms_eval (k : Coeff) (x y : ℝ) :
    evalTerms Coeff.val x y (a.commonTerms i j k)=
      a.trial.commonN (a.spot i x) (a.spot j y) k.val := by
  simp [commonTerms,Trial.commonN,Trial.dot,Node.U,basis]
  ring

private theorem even_s {d : Fin 4} (h : d=0 ∨ d=2) : S d=0 := by
  rcases h with rfl|rfl <;> rfl

private theorem odd_c {d : Fin 4} (h : ¬(d=0 ∨ d=2)) : C d=0 := by
  fin_cases d <;> first | rfl | exact absurd (by decide) h

variable (hx : 0≤x) (hx' : x≤1) (hy : 0≤y) (hy' : y≤1)
include hx hx' hy hy'

theorem straightTerms_eval :
    evalTerms Coeff.val x y (a.straightTerms i j)=
      a.trial.straightN (a.spot i x) (a.spot j y) := by
  simp [straightTerms,Trial.straightN,a.commonTerms_eval,
    a.IP_eval i hx hx',a.IP_eval j hy hy',a.QP_eval i hx hx',a.QP_eval j hy hy',Node.U]
  ring

theorem turnTerms_eval :
    evalTerms Coeff.val x y (a.turnTerms i j)=
      a.trial.turnN (a.spot i x) (a.spot j y) := by
  simp [turnTerms,Trial.turnN,a.commonTerms_eval,
    a.IP_eval i hx hx',a.IP_eval j hy hy',a.QP_eval i hx hx',a.QP_eval j hy hy',Node.U]
  ring

theorem rawTerms_eval :
    evalTerms Coeff.val x y (a.rawTerms i j)=a.trial.rawN (a.spot i x) (a.spot j y) := by
  unfold rawTerms Trial.rawN
  simp only [spot_i]
  split
  · rename_i h
    simp [even_s h,a.straightTerms_eval i j hx hx' hy hy',
      a.pP_eval i hx hx',a.pP_eval j hy hy',Node.iu3]
    ring
  · rename_i h
    simp [odd_c h,a.turnTerms_eval i j hx hx' hy hy',
      a.pP_eval i hx hx',a.pP_eval j hy hy',Node.iu3]
    ring

theorem chargeTerms_eval :
    evalTerms Coeff.val x y (a.chargeTerms i j)=a.trial.chargeN (a.spot i x) (a.spot j y) := by
  unfold chargeTerms Trial.chargeN
  simp only [spot_i]
  split
  · norm_num [a.rawTerms_eval i j hx hx' hy hy',Node.iu3]
    ring
  · exact a.rawTerms_eval i j hx hx' hy hy'

omit hx hx' hy hy' in
theorem pairTerms_eval (b : Bool) (hx : 0≤x) (hx' : x≤1) (hy : 0≤y) (hy' : y≤1) :
    evalTerms Coeff.val x y (a.pairTerms i j b)=
      a.trial.eqN (a.spot i x) (a.spot j y)+
      (if b then a.trial.chargeN (a.spot i x) (a.spot j y) else 0) := by
  cases b <;> simp [pairTerms,a.eqTerms_eval i j hx hx' hy hy',a.chargeTerms_eval i j hx hx' hy hy']

end KuramotoCore.Round12.SmallArc.Model
end

#print axioms KuramotoCore.Round12.SmallArc.Model.pairTerms_eval
