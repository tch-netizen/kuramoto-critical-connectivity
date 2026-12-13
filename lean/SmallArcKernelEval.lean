import SmallArcPairTerms
import SmallArcPointEval

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open SmallSign Arc

@[simp] theorem modePx_val (i : Fin 4) : (modePx i).val=modeP i := by
  fin_cases i <;> norm_num [modePx,modeP]

theorem modeC_eq (i : Fin 4) : modeC i=S i := rfl

theorem eval_terms4 (x y : ℝ) (f : Fin 4 → Terms Coeff) :
    evalTerms Coeff.val x y (terms4 f)=∑i,evalTerms Coeff.val x y (f i) := by
  simp only [terms4,evalTerms_append,Fin.sum_univ_four]

namespace Model

variable (a : Model) (i j : Tag) {x y : ℝ}

@[simp] theorem spot_i : (a.spot i x).i=i.1 := rfl
@[simp] theorem spot_z : (a.spot i x).z=chartZ i.2 x := rfl
@[simp] theorem spot_u : (a.spot i x).u=chartU x := rfl
@[simp] theorem trial_wx : a.trial.wx=a.wx.val := rfl
@[simp] theorem trial_wy : a.trial.wy=a.wy.val := rfl
@[simp] theorem trial_beta : a.trial.beta=a.beta.val := rfl
@[simp] theorem trial_delta : a.trial.delta=a.delta.val := rfl
@[simp] theorem trial_gamma : a.trial.gamma=a.gamma.val := rfl
@[simp] theorem trial_proj (k m : Fin 4) : a.trial.proj k m=(a.proj k m).val := rfl

variable (hx : 0≤x) (hx' : x≤1) (hy : 0≤y) (hy' : y≤1)
include hx hx' hy hy'

set_option maxHeartbeats 1200000

theorem direct_eval :
    evalTerms Coeff.val x y (a.directTerms i j)=a.trial.directN (a.spot i x) (a.spot j y) := by
  unfold directTerms Trial.directN
  simp only [spot_i]
  generalize j.1-i.1=k
  fin_cases k <;>
    simp [a.capP_eval i _ hx hx',a.QP_eval j hy hy',a.IP_eval i hx hx',
      NP_eval hx hx',NP_eval hy hy',Node.N,Trial.dot] <;> ring

theorem projection_eval :
    evalTerms Coeff.val x y (a.projectionTerms i j)=
      bil a.trial.proj ((a.spot i x).vec a.trial) ((a.spot j y).vec a.trial)/2 := by
  simp only [projectionTerms,eval_terms4,bil,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  norm_num [a.vecP_eval i b hx hx',a.vecP_eval j c hy hy']
  ring

theorem correction_eval :
    evalTerms Coeff.val x y (a.correctionTerms i j)=
      a.trial.correctionN (a.spot i x) (a.spot j y) := by
  simp [correctionTerms,Trial.correctionN,a.projection_eval i j hx hx' hy hy',
    a.schurP_eval i hx hx',a.schurP_eval j hy hy',Node.phi]
  ring

theorem kernel_eval :
    evalTerms Coeff.val x y (a.kernelTerms i j)=a.trial.kernelN (a.spot i x) (a.spot j y)+35/1000 := by
  simp only [kernelTerms,evalTerms_append,evalTerms_cons,evalTerms_nil,Terms.eval_flip]
  norm_num [Trial.kernelN,modeC_eq,a.direct_eval i j hx hx' hy hy',
    a.direct_eval j i hy hy' hx hx',a.correction_eval i j hx hx' hy hy',
    a.EP_eval i hx hx',a.EP_eval j hy hy',vCap]
  ring

theorem eqTerms_eval :
    evalTerms Coeff.val x y (a.eqTerms i j)=a.trial.eqN (a.spot i x) (a.spot j y) := by
  norm_num [eqTerms,Trial.eqN,a.kernel_eval i j hx hx' hy hy',Node.iu3,
    a.BP_eval i hx hx',a.BP_eval j hy hy',totalCap]
  ring

end Model
end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Model.eqTerms_eval
