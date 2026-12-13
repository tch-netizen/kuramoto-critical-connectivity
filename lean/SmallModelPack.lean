import SmallModelAxes
import SmallModelCorners

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc SmallSign

structure Frame where
  x : Coeff
  y : Coeff
  kx : Fin 4 → Coeff
  ky : Fin 4 → Coeff

def Frame.axes (f : Frame) : AxisData :=
  ⟨f.x.val,f.y.val,fun i=>(f.kx i).val,fun i=>(f.ky i).val⟩

def starFrame : Frame := ⟨axCoeff,ayCoeff,axesKX,axesKY⟩

theorem starFrame_axes : starFrame.axes=criticalAxes := by
  rw [starFrame,Frame.axes]
  dsimp only
  rw [axesKX_val,axesKY_val]
  rfl

def starG := axCoeff*kCCoeff+ayCoeff*(kZeroCoeff-kOneCoeff)
def starFlat := starG*iwCoeff
def starSteep := starG*wCoeff

def bySign {α : Type} (p n : Fin 4 → α) (i : Fin 4) (s : Bool) := if s then n i else p i

structure Bounds where
  x0 : Fin 4 → Coeff
  x1 : Fin 4 → Coeff
  y1 : Fin 4 → Coeff
  y3 : Fin 4 → Coeff
  i1 : Coeff
  i3 : Coeff

structure Curve where
  right : Fin 4 → Bool → Fin 5 → Coeff
  left : Fin 4 → Bool → Fin 5 → Coeff
  B : Fin 4 → Bool → Fin 5 → Coeff
  E : Fin 4 → Bool → Fin 5 → Coeff
  taper : Fin 4 → Bool
  eta0 : Fin 4 → Bool → Fin 2 → Coeff
  eta1 : Fin 4 → Bool → Fin 2 → Coeff
  add1 : Fin 4 → Bool → Coeff
  add3 : Fin 4 → Bool → Coeff
  beta : Coeff
  delta : Coeff
  scale : Coeff

def Curve.cap (z : Curve) (b : Bounds) (i : Fin 4) (s : Bool) (k : Fin 4) (u : Fin 2) :=
  z.eta0 i s u*b.x0 k+z.eta1 i s u*b.x1 k+z.add1 i s*b.y1 k+z.add3 i s*b.y3 k

def packModel (f : Frame) (v : SchurData) (z : Curve) (b : Bounds) : Model :=
  ⟨f.x,f.y,f.kx,f.ky,z.right,z.left,z.B,z.E,z.taper,z.cap b,z.eta0,z.eta1,z.add1,z.add3,
    fun i j=>Coeff.rat (v.P i j) v.den,fun i=>Coeff.rat (v.Q i) v.den,
    Coeff.rat v.g v.den,z.beta,z.delta,z.scale⟩

def Model.Squares (a : Model) :=
  SchurPass a.trial.Gmat a.trial.proj a.trial.q a.trial.gamma ∧
    ∀i j,a.trial.proj i j=a.trial.proj j i

theorem pack_squares {f : Frame} {v : SchurData} {z : Curve} {b : Bounds} {a : AxisData}
    (hg : v.Good a) (he : f.axes=a) : (packModel f v z b).Squares := by
  subst a
  exact SchurData.use (t:=(packModel f v z b).trial) hg ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.starFrame_axes
#print axioms KuramotoCore.Round12.SmallArc.pack_squares
