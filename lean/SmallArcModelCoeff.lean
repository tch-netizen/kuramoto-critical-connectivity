import SmallModel

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc SmallSign

def Cx : Fin 4 → Coeff := ![1,0,-1,0]
def Sx : Fin 4 → Coeff := ![0,1,0,-1]

@[simp] theorem Cx_val (i : Fin 4) : (Cx i).val=C i := by
  fin_cases i <;> norm_num [Cx,C]

@[simp] theorem Sx_val (i : Fin 4) : (Sx i).val=S i := by
  fin_cases i <;> norm_num [Sx,S]

namespace Model

variable (a : Model)

def aC (i : Fin 4) := 2+a.wx*(a.kx i)^2+a.wy*(a.ky i)^2
def weightC (i : Fin 4) := a.wx*(Cx i)^2+a.wy*(Sx i)^2
def gRC (i : Fin 4) :=
  a.wx*(Cx (i+1)-Cx i)*a.kx i+a.wy*(Sx (i+1)-Sx i)*a.ky i
def gLC (i : Fin 4) :=
  a.wx*(Cx i-Cx (i+3))*a.kx i+a.wy*(Sx i-Sx (i+3))*a.ky i

@[simp] theorem aC_val (i : Fin 4) : (a.aC i).val=a.trial.a i := by
  simp [aC,Trial.a,Trial.dot,Trial.k,trial]
  ring

@[simp] theorem weightC_val (i : Fin 4) : (a.weightC i).val=a.trial.weight i := by
  simp [weightC,Trial.weight,Trial.dot,basis,trial]
  ring

@[simp] theorem gRC_val (i : Fin 4) : (a.gRC i).val=a.trial.gR i := by
  simp [gRC,Trial.gR,Trial.dot,Trial.k,basis,step,trial]

@[simp] theorem gLC_val (i : Fin 4) : (a.gLC i).val=a.trial.gL i := by
  have h : i+3+1=i := by fin_cases i <;> rfl
  simp [gLC,Trial.gL,Trial.dot,Trial.k,basis,step,trial,h]

end Model
end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Model.aC_val
#print axioms KuramotoCore.Round12.SmallArc.Model.gLC_val
