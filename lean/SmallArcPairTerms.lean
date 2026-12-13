import SmallArcPointCoeff
import SmallSignTerms

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open SmallSign

def modePx : Fin 4 → Coeff := ![1,-1,0,-1]
def terms4 (f : Fin 4 → Terms Coeff) := f 0++f 1++f 2++f 3

namespace Model
variable (a : Model) (i j : Tag)

def directTerms : Terms Coeff :=
  [(1,a.capP i j.1,NP)] ++
  ![[(-1,NP,a.QP j),(-a.wx,a.rXP i,a.rXP j),(-a.wy,a.rYP i,a.rYP j),
     (-a.wx,a.TXP i,a.TXP j),(-a.wy,a.TYP i,a.TYP j)],
    [(-1,a.IP i,NP),(2,a.stepT i i.1,NP),(2,NP,a.stepT j i.1),
      (2*a.wx,a.TXP i,a.rXP j),(2*a.wy,a.TYP i,a.rYP j),
      (-2*a.wx,a.rXP i,a.TXP j),(-2*a.wy,a.rYP i,a.TYP j)],
    [],[(1,a.IP i,NP)]] (j.1-i.1)

def projectionTerms : Terms Coeff :=
  terms4 fun b=>terms4 fun c=>[(a.proj b c*Coeff.rat 1 2,a.vecP i b,a.vecP j c)]

def correctionTerms : Terms Coeff :=
  [(-2*a.gamma,phiP i,phiP j),(1,phiP i,a.schurP j),(1,a.schurP i,phiP j)] ++
  a.projectionTerms i j

def kernelTerms : Terms Coeff :=
  a.directTerms i j ++ Terms.flip (a.directTerms j i) ++ a.correctionTerms i j ++
  [(Coeff.rat (-1000000) 2391,a.EP i,uP),(Coeff.rat (-1000000) 2391,uP,a.EP j),
    (a.beta*modePx i.1*modePx j.1+a.delta*Sx i.1*Sx j.1+Coeff.rat 35 1000,1,1)]

def eqTerms : Terms Coeff :=
  Terms.shift (-1) (zP i^2) (zP j^2) (a.kernelTerms i j) ++
  [(Coeff.rat 10000 38253,zP i^2*a.BP i,iu3P),(Coeff.rat 10000 38253,iu3P,zP j^2*a.BP j)]

def commonTerms (k : Coeff) : Terms Coeff :=
  let x := Cx i.1-Cx j.1
  let y := Sx i.1-Sx j.1
  [(a.wx*x*x+a.wy*y*y-k,UP i,UP j),
   (2*x*a.wx,a.JXP i,UP j),(2*y*a.wy,a.JYP i,UP j),
   (-2*x*a.wx,UP i,a.JXP j),(-2*y*a.wy,UP i,a.JYP j),
   (-2*a.wx,a.JXP i,a.JXP j),(-2*a.wy,a.JYP i,a.JYP j)]

def straightTerms : Terms Coeff :=
  [(1,zP i^2*a.QP i,UP j),(1,UP i,zP j^2*a.QP j),
   (1,zP i^2*a.IP i,zP j*UP j),(1,zP i*UP i,zP j^2*a.IP j),
   (-4,zP i*UP i,zP j*UP j)] ++
  a.commonTerms i j 0 ++ Terms.shift 1 (zP i) (zP j) (a.commonTerms i j 0)

def turnTerms : Terms Coeff :=
  [(1,zP i^2*a.IP i,UP j),(-1,UP i,zP j^2*a.IP j),
   (-1,zP i^2*a.QP i,zP j*UP j),(1,zP i*UP i,zP j^2*a.QP j)] ++
  Terms.shift 1 (zP i) 1 (a.commonTerms i j 2) ++
  Terms.shift (-1) 1 (zP j) (a.commonTerms i j 2)

def rawTerms : Terms Coeff :=
  [(1,zP i^2*a.pP i,iu3P),(1,iu3P,zP j^2*a.pP j)] ++
  if j.1-i.1=0 ∨ j.1-i.1=2 then
    Terms.shift (Cx (j.1-i.1)) 1 1 (a.straightTerms i j)
  else
    Terms.shift (Sx (j.1-i.1)) 1 1 (a.turnTerms i j)

def chargeTerms : Terms Coeff :=
  if j.1-i.1=2 then Terms.shift (-1) 1 1 (a.rawTerms i j) ++
    [(Coeff.rat (-79) 1000,iu3P,iu3P)] else a.rawTerms i j

def pairTerms (b : Bool) : Terms Coeff :=
  if b then a.eqTerms i j ++ a.chargeTerms i j else a.eqTerms i j

end Model
end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Model.eqTerms
#print axioms KuramotoCore.Round12.SmallArc.Model.chargeTerms
#print axioms KuramotoCore.Round12.SmallArc.Model.pairTerms
