import SmallArcPointCoeff

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open SmallSign

@[simp] theorem litP_eval (c : Coeff) (x : ℝ) : (litP c).eval Coeff.val x=c.val := rfl

@[simp] theorem argP_eval (x : ℝ) : argP.eval Coeff.val x=20711/50000*x := by
  norm_num [argP,SmallSign.width]

@[simp] theorem halfP_eval (x : ℝ) : halfP.eval Coeff.val x=1/2 := by
  norm_num [halfP]

@[simp] theorem denPP_eval (x : ℝ) : denPP.eval Coeff.val x=denP x := by
  simp [denPP,denP]

@[simp] theorem denQP_eval (x : ℝ) : denQP.eval Coeff.val x=denQ x := by
  simp [denQP,denQ]

@[simp] theorem hP_eval (x : ℝ) : hP.eval Coeff.val x=chartH x := by
  simp [hP,chartH,div_eq_mul_inv]

@[simp] theorem zP_eval (i : Tag) (x : ℝ) : (zP i).eval Coeff.val x=chartZ i.2 x := by
  unfold zP chartZ
  split <;> simp

@[simp] theorem UP_eval (i : Tag) (x : ℝ) : (UP i).eval Coeff.val x=1+(chartZ i.2 x)^2 := by
  simp [UP]

@[simp] theorem uP_eval (x : ℝ) : uP.eval Coeff.val x=chartU x := by
  simp [uP,chartU,div_eq_mul_inv]

@[simp] theorem iu3P_eval (x : ℝ) : iu3P.eval Coeff.val x=1/(chartU x)^3 := by
  simp [iu3P,chartU,div_eq_mul_inv,mul_comm,←inv_pow,mul_inv_rev]

variable {x : ℝ}

theorem chart_one (x : ℝ) : 1+chartU x=2/denQ x := by
  have h : 0<denQ x := by unfold denQ; positivity
  rw [chartU]
  field_simp [h.ne']
  unfold denP denQ
  ring

@[simp] theorem NP_eval {x : ℝ} (hx : 0≤x) (hx' : x≤1) :
    NP.eval Coeff.val x=1/(chartU x*(1+chartU x)) := by
  obtain ⟨hp,hq,_⟩ := den_pos hx hx'
  rw [chart_one]
  simp only [NP,SmallSign.Poly.eval_mul,SmallSign.Poly.eval_pow,SmallSign.Poly.eval_invP,
    halfP_eval,denQP_eval,chartU]
  field_simp [hp.ne',hq.ne']
  ring

@[simp] theorem phiP_eval (i : Tag) (x : ℝ) :
    (phiP i).eval Coeff.val x=chartZ i.2 x*(2*chartU x+1/(1+chartU x)) := by
  rw [chart_one]
  simp [phiP,div_eq_mul_inv]
  ring_nf
  simp

@[simp] theorem tauP_eval (hx : 0≤x) (hx' : x≤1) :
    tauP.eval Coeff.val x=Model.tau (chartH x) := by
  obtain ⟨hp,_,hg⟩ := den_pos hx hx'
  have he : 1+4*chartH x=denG x/denP x := by
    unfold chartH
    field_simp [hp.ne']
    unfold denP denG
    ring
  rw [Model.tau,he]
  simp only [tauP,SmallSign.Poly.eval_mul,SmallSign.Poly.eval_num,Nat.cast_ofNat,
    argP_eval,SmallSign.Poly.eval_invG,chartH]
  field_simp [hp.ne',hg.ne']
  ring

@[simp] theorem fourP_eval (v : Fin 5 → Coeff) (hx : 0≤x) (hx' : x≤1) :
    (fourP v).eval Coeff.val x=Model.b4 v (Model.tau (chartH x)) := by
  simp [fourP,Model.b4,tauP_eval hx hx']

@[simp] theorem oneP_eval (v : Fin 2 → Coeff) (hx : 0≤x) (hx' : x≤1) :
    (oneP v).eval Coeff.val x=Model.b1 v (Model.tau (chartH x)) := by
  simp [oneP,Model.b1,tauP_eval hx hx']

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.fourP_eval
#print axioms KuramotoCore.Round12.SmallArc.oneP_eval
