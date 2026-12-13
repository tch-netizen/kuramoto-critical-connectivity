import SmallArcRule
import SmallSignCoeff
import SmallSchurAxes

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc SmallSign

structure Model where
  wx : Coeff
  wy : Coeff
  kx : Fin 4 → Coeff
  ky : Fin 4 → Coeff
  right : Fin 4 → Bool → Fin 5 → Coeff
  left : Fin 4 → Bool → Fin 5 → Coeff
  B : Fin 4 → Bool → Fin 5 → Coeff
  E : Fin 4 → Bool → Fin 5 → Coeff
  taper : Fin 4 → Bool
  cap : Fin 4 → Bool → Fin 4 → Fin 2 → Coeff
  eta0 : Fin 4 → Bool → Fin 2 → Coeff
  eta1 : Fin 4 → Bool → Fin 2 → Coeff
  add1 : Fin 4 → Bool → Coeff
  add3 : Fin 4 → Bool → Coeff
  proj : Fin 4 → Fin 4 → Coeff
  q : Fin 4 → Coeff
  gamma : Coeff
  beta : Coeff
  delta : Coeff
  scale : Coeff

namespace Model

def sign (U : Point) : Bool := decide (U.z<0)
def tau (h : ℝ) := 5*h/(1+4*h)
def b4 (v : Fin 5 → Coeff) (t : ℝ) :=
  (v 0).val*(1-t)^4+4*(v 1).val*t*(1-t)^3+6*(v 2).val*t^2*(1-t)^2+
    4*(v 3).val*t^3*(1-t)+(v 4).val*t^4
def b1 (v : Fin 2 → Coeff) (t : ℝ) := (v 0).val*(1-t)+(v 1).val*t

variable (a : Model)

def trial : Trial where
  wx := a.wx.val
  wy := a.wy.val
  kx i := (a.kx i).val
  ky i := (a.ky i).val
  right U := b4 (a.right U.i (sign U)) (tau |U.z|)
  left U := b4 (a.left U.i (sign U)) (tau |U.z|)
  B U := |U.z| *b4 (a.B U.i (sign U)) (tau |U.z|)
  E U := (if a.taper U.i then |U.z| else 1)*b4 (a.E U.i (sign U)) (tau |U.z|)
  cap U k := b1 (a.cap U.i (sign U) k) (tau |U.z|)
  proj i j := (a.proj i j).val
  q i := (a.q i).val
  gamma := a.gamma.val
  beta := a.beta.val
  delta := a.delta.val

def tariff : Tariff where
  eta0 U := b1 (a.eta0 U.i (sign U)) (tau |U.z|)
  eta1 U := b1 (a.eta1 U.i (sign U)) (tau |U.z|)
  add1 U := (a.add1 U.i (sign U)).val
  add3 U := (a.add3 U.i (sign U)).val

def rule : Rule := ⟨a.trial,a.tariff,a.scale.val⟩

end Model

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Model.trial
#print axioms KuramotoCore.Round12.SmallArc.Model.rule
