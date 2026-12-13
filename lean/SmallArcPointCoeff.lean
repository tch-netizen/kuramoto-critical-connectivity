import SmallArcModelCoeff
import SmallArcNode
import SmallSignClear

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open SmallSign

abbrev Tag := Fin 4 × Bool
abbrev Pol := SmallSign.Poly Coeff

def litP (a : Coeff) : Pol := .ofScalar a
def argP : Pol := litP SmallSign.width * (.var : Pol)
def denPP : Pol := 1-argP^2
def denQP : Pol := 1+argP^2
def halfP : Pol := litP (Coeff.rat 1 2)
def hP : Pol := 2*argP*(.invP : Pol)
def tauP : Pol := 10*argP*(.invG : Pol)
def uP : Pol := denPP*(.invQ : Pol)
def iu3P : Pol := (denQP*(.invP : Pol))^3
def NP : Pol := halfP*denQP^2*(.invP : Pol)
def zP (i : Tag) : Pol := if i.2 then -hP else hP
def UP (i : Tag) : Pol := 1+zP i^2
def phiP (i : Tag) : Pol := zP i*(2*uP+halfP*denQP)

def fourP (v : Fin 5 → Coeff) : Pol :=
  litP (v 0)*(1-tauP)^4+4*litP (v 1)*tauP*(1-tauP)^3+
  6*litP (v 2)*tauP^2*(1-tauP)^2+4*litP (v 3)*tauP^3*(1-tauP)+litP (v 4)*tauP^4

def oneP (v : Fin 2 → Coeff) : Pol := litP (v 0)*(1-tauP)+litP (v 1)*tauP

def dotP (a : Model) (x y : Coeff) (u v : Pol) :=
  litP (x*a.wx)*u+litP (y*a.wy)*v

namespace Model
variable (a : Model) (i : Tag)

def rightP := fourP (a.right i.1 i.2)
def leftP := fourP (a.left i.1 i.2)
def BP := hP*fourP (a.B i.1 i.2)
def EP := if a.taper i.1 then hP*fourP (a.E i.1 i.2) else fourP (a.E i.1 i.2)
def capP (j : Fin 4) := oneP (a.cap i.1 i.2 j)
def pP := litP (a.gRC i.1+a.gLC i.1)+(a.rightP i+a.leftP i)*halfP
def bP := (a.leftP i-a.rightP i)*halfP
def QP := litP (a.aC i.1)+litP (a.weightC (i.1+1))*zP i^2+a.bP i*zP i
def IP := 2*litP (a.weightC i.1)*zP i-a.bP i-
  2*litP (a.wx*Cx i.1*a.kx i.1+a.wy*Sx i.1*a.ky i.1)
def rXP := litP (Cx i.1)+zP i*litP (a.kx i.1)
def rYP := litP (Sx i.1)+zP i*litP (a.ky i.1)
def TXP := litP (a.kx i.1)-zP i*litP (Cx i.1)
def TYP := litP (a.ky i.1)-zP i*litP (Sx i.1)
def JXP := zP i*a.TXP i
def JYP := zP i*a.TYP i
def stepT (k : Fin 4) := dotP a (Cx (k+1)-Cx k) (Sx (k+1)-Sx k) (a.TXP i) (a.TYP i)
def stepR (k : Fin 4) := dotP a (Cx (k+1)-Cx k) (Sx (k+1)-Sx k) (a.rXP i) (a.rYP i)
def kT (k : Fin 4) := dotP a (a.kx k) (a.ky k) (a.TXP i) (a.TYP i)
def kR (k : Fin 4) := dotP a (a.kx k) (a.ky k) (a.rXP i) (a.rYP i)

def vecP (j : Fin 4) : Pol :=
  ![a.IP i+2*a.kR i i.1,
    -a.QP i-2*a.stepR i i.1-2*a.kT i (i.1+1),
    0,
    a.QP i-2*a.stepR i (i.1+3)+2*a.kT i (i.1+3)] (j-i.1)

def schurP :=
  litP (a.q 0)*a.vecP i 0+litP (a.q 1)*a.vecP i 1+
  litP (a.q 2)*a.vecP i 2+litP (a.q 3)*a.vecP i 3

end Model
end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Model.vecP
#print axioms KuramotoCore.Round12.SmallArc.Model.schurP
