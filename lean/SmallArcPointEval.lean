import SmallArcChartEval

noncomputable section
namespace KuramotoCore.Round12.SmallArc.Model
open SmallSign Arc

variable (a : Model) (i : Tag) {x : ℝ}

abbrev spot (a : Model) (i : Tag) (x : ℝ) := a.node i.1 i.2 x

@[simp] theorem BP_eval (hx : 0≤x) (hx' : x≤1) :
    (a.BP i).eval Coeff.val x=(a.spot i x).B := by
  simp only [BP,SmallSign.Poly.eval_mul,hP_eval,fourP_eval _ hx hx']
  rfl

@[simp] theorem EP_eval (hx : 0≤x) (hx' : x≤1) :
    (a.EP i).eval Coeff.val x=(a.spot i x).E := by
  unfold EP
  split <;> rename_i h <;> simp [spot,node,h,fourP_eval _ hx hx']

@[simp] theorem capP_eval (j : Fin 4) (hx : 0≤x) (hx' : x≤1) :
    (a.capP i j).eval Coeff.val x=(a.spot i x).cap j := by
  exact oneP_eval _ hx hx'

@[simp] theorem pP_eval (hx : 0≤x) (hx' : x≤1) :
    (a.pP i).eval Coeff.val x=(a.spot i x).p := by
  simp [pP,rightP,leftP,spot,node,fourP_eval _ hx hx']
  ring

@[simp] theorem QP_eval (hx : 0≤x) (hx' : x≤1) :
    (a.QP i).eval Coeff.val x=(a.spot i x).Q := by
  simp [QP,bP,rightP,leftP,spot,node,fourP_eval _ hx hx']
  ring_nf
  simp

@[simp] theorem IP_eval (hx : 0≤x) (hx' : x≤1) :
    (a.IP i).eval Coeff.val x=(a.spot i x).I := by
  simp [IP,bP,rightP,leftP,spot,node,fourP_eval _ hx hx',Trial.dot,Trial.k,basis]
  change _=2*a.trial.weight i.1*chartZ i.2 x-
      (b4 (a.left i.1 i.2) (tau (chartH x))-b4 (a.right i.1 i.2) (tau (chartH x)))/2-
      2*(a.wx.val*C i.1*(a.kx i.1).val+a.wy.val*S i.1*(a.ky i.1).val)
  ring

variable (x : ℝ)

@[simp] theorem rXP_eval :
    (a.rXP i).eval Coeff.val x=((a.spot i x).r a.trial).1 := by simp [rXP]; rfl

@[simp] theorem rYP_eval :
    (a.rYP i).eval Coeff.val x=((a.spot i x).r a.trial).2 := by simp [rYP]; rfl

@[simp] theorem TXP_eval :
    (a.TXP i).eval Coeff.val x=((a.spot i x).T a.trial).1 := by simp [TXP]; rfl

@[simp] theorem TYP_eval :
    (a.TYP i).eval Coeff.val x=((a.spot i x).T a.trial).2 := by simp [TYP]; rfl

@[simp] theorem JXP_eval :
    (a.JXP i).eval Coeff.val x=((a.spot i x).J a.trial).1 := by simp [JXP]; rfl

@[simp] theorem JYP_eval :
    (a.JYP i).eval Coeff.val x=((a.spot i x).J a.trial).2 := by simp [JYP]; rfl

@[simp] theorem stepT_eval (k : Fin 4) :
    (a.stepT i k).eval Coeff.val x=a.trial.dot (step k) ((a.spot i x).T a.trial) := by
  simp [stepT,dotP,Trial.dot,step,basis]
  rw [mul_comm _ a.wx.val,mul_comm _ a.wy.val]
  rfl

@[simp] theorem stepR_eval (k : Fin 4) :
    (a.stepR i k).eval Coeff.val x=a.trial.dot (step k) ((a.spot i x).r a.trial) := by
  simp [stepR,dotP,Trial.dot,step,basis]
  rw [mul_comm _ a.wx.val,mul_comm _ a.wy.val]
  rfl

@[simp] theorem kT_eval (k : Fin 4) :
    (a.kT i k).eval Coeff.val x=a.trial.dot (a.trial.k k) ((a.spot i x).T a.trial) := by
  simp [kT,dotP,Trial.dot,Trial.k]
  rw [mul_comm _ a.wx.val,mul_comm _ a.wy.val]
  rfl

@[simp] theorem kR_eval (k : Fin 4) :
    (a.kR i k).eval Coeff.val x=a.trial.dot (a.trial.k k) ((a.spot i x).r a.trial) := by
  simp [kR,dotP,Trial.dot,Trial.k]
  rw [mul_comm _ a.wx.val,mul_comm _ a.wy.val]
  rfl

variable {x : ℝ}

@[simp] theorem vecP_eval (j : Fin 4) (hx : 0≤x) (hx' : x≤1) :
    (a.vecP i j).eval Coeff.val x=(a.spot i x).vec a.trial j := by
  unfold vecP Node.vec
  rw [show (a.spot i x).i=i.1 from rfl]
  generalize j-i.1=k
  fin_cases k <;> simp [IP_eval _ _ hx hx',QP_eval _ _ hx hx']

@[simp] theorem schurP_eval (hx : 0≤x) (hx' : x≤1) :
    (a.schurP i).eval Coeff.val x=dotProduct a.trial.q ((a.spot i x).vec a.trial) := by
  simp [schurP,vecP_eval _ _ _ hx hx',dotProduct,Fin.sum_univ_four]
  rfl

end KuramotoCore.Round12.SmallArc.Model
end

#print axioms KuramotoCore.Round12.SmallArc.Model.vecP_eval
#print axioms KuramotoCore.Round12.SmallArc.Model.schurP_eval
