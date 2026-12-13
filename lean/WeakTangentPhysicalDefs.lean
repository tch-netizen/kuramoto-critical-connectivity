import WeakTangentDefs
import QuarterSupport

noncomputable section

namespace KuramotoCore.QuarterKernel.WeakTangent

open QuarterSupport

def trialC (i : Fin 4) (x : ℝ) : ℝ := quarterCos i + kCos i*x
def trialS (i : Fin 4) (x : ℝ) : ℝ := quarterSin i + kSin i*x
def jumpSq (i j : Fin 4) (x y : ℝ) : ℝ :=
  A*(trialC i x - trialC j y)^2 + (trialS i x - trialS j y)^2

def crossDot (i : Fin 4) : ℝ :=
  A*kCos i*kCos (i+1) + kSin i*kSin (i+1)
def pureCube (i : Fin 4) : ℝ := P/3+normK i-J i
def mix21 (i : Fin 4) : ℝ := -(P+normK i+2*crossDot i)
def mix12 (i : Fin 4) : ℝ := P+normK (i+1)+2*crossDot i

def edgePoly (m : Fin 4 → ℝ) (i : Fin 4) (x y : ℝ) : ℝ :=
  -2*(x-y)*(gR i*x-gL (i+1)*y) - (ell m i*x^2-ell m (i+1)*y^2) +
    cubic i x y

def edgeFull (m S V U : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (-2*gR i-ell m i)*V i*m (i+1) +
    (-2*gL (i+1)+ell m (i+1))*m i*V (i+1) +
    2*(gR i+gL (i+1))*S i*S (i+1) +
    pureCube i*U i*m (i+1) - pureCube (i+1)*m i*U (i+1) +
    mix21 i*V i*S (i+1) + mix12 i*S i*V (i+1)

theorem cubic_expansion (i : Fin 4) (x y : ℝ) :
    cubic i x y = pureCube i*x^3-pureCube (i+1)*y^3 +
      mix21 i*x^2*y + mix12 i*x*y^2 := by
  unfold cubic H pureCube mix21 mix12 jumpK normK crossDot
  ring

theorem edgePoly_expansion (m : Fin 4 → ℝ) (i : Fin 4) (x y : ℝ) :
    edgePoly m i x y =
      (-2*gR i-ell m i)*x^2 + (-2*gL (i+1)+ell m (i+1))*y^2 +
      2*(gR i+gL (i+1))*x*y + pureCube i*x^3 - pureCube (i+1)*y^3 +
      mix21 i*x^2*y + mix12 i*x*y^2 := by
  unfold edgePoly
  rw [cubic_expansion]
  ring

theorem jumpSq_same (i : Fin 4) (x y : ℝ) :
    jumpSq i i x y = normK i*(x-y)^2 := by
  unfold jumpSq trialC trialS normK
  ring

theorem jumpSq_cross (i : Fin 4) (x y : ℝ) :
    jumpSq i (i+1) x y =
      P - 2*(gR i*x-gL (i+1)*y)+jumpK i x y := by
  fin_cases i
  · change A*((1+0*x)-(0+ -KC*y))^2 +
        ((0+K0*x)-(1+ -K1*y))^2 =
        A+1-2*(K0*x-(A*KC-K1)*y)+(A*(0*x- -KC*y)^2+(K0*x- -K1*y)^2)
    ring
  · change A*((0+ -KC*x)-(-1+0*y))^2 +
        ((1+ -K1*x)-(0+ -K2*y))^2 =
        A+1-2*((A*KC+K1)*x-K2*y)+(A*(-KC*x- 0*y)^2+(-K1*x- -K2*y)^2)
    ring
  · change A*((-1+0*x)-(0+KC*y))^2 +
        ((0+ -K2*x)-(-1+ -K1*y))^2 =
        A+1-2*(K2*x-(A*KC+K1)*y)+(A*(0*x- KC*y)^2+(-K2*x- -K1*y)^2)
    ring
  · change A*((0+KC*x)-(1+0*y))^2 +
        ((-1+ -K1*x)-(0+K0*y))^2 =
        A+1-2*((A*KC-K1)*x-K0*y)+(A*(KC*x- 0*y)^2+(-K1*x- K0*y)^2)
    ring

end KuramotoCore.QuarterKernel.WeakTangent

end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.edgePoly_expansion
#print axioms KuramotoCore.QuarterKernel.WeakTangent.jumpSq_cross
