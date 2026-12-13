import QuarticMean
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered

noncomputable section
namespace KuramotoCore.Round12.Hull
open Real

def b5 (x : ℝ) : Fin 11 → ℝ :=
  ![1,cos x,sin x,cos (2*x),sin (2*x),cos (3*x),sin (3*x),cos (4*x),sin (4*x),
    cos (5*x),sin (5*x)]

def c5 (x : ℝ) : Fin 10 → ℝ :=
  ![cos x,sin x,cos (2*x),sin (2*x),cos (3*x),sin (3*x),cos (4*x),sin (4*x),
    cos (5*x),sin (5*x)]

def e (x : ℝ) : Fin 6 → ℝ :=
  ![1,cos x,sin x,cos (2*x),cos (4*x),sin (4*x)]

structure Data where
  A : ℝ → ℝ
  B : ℝ → ℝ
  J : ℝ → Fin 6 → ℝ
  s : ℝ
  f : Matrix (Fin 10) (Fin 10) ℝ
  M : Matrix (Fin 11) (Fin 11) ℝ

def Data.P (D : Data) (x y : ℝ) : ℝ :=
  sin (2*x)^2*dotProduct (D.J x) (e y)+sin (2*y)^2*dotProduct (D.J y) (e x)-
  2*sin (2*x)*sin (2*y)*(dotProduct (b5 x) (D.M.mulVec (b5 y))-D.s*cos (2*(x-y)))

def Data.K (D : Data) (x y : ℝ) : ℝ :=
  sin (2*x)^2*D.A x+sin (2*y)^2*D.A y+sin (x-y)*(D.B x-D.B y)+
  cos (x-y)*dotProduct (c5 x-c5 y) (D.f.mulVec (c5 x-c5 y))

def Data.row (D : Data) (μ X Y Z R x : ℝ) : ℝ :=
  μ*D.A x - dotProduct (D.J x) ![1,X,Y,Z,R,0] - D.s*(1-R)/2

structure Data.Valid (D : Data) : Prop where
  s_nonneg : 0≤D.s
  f_psd : D.f.PosSemidef
  M_psd : D.M.PosSemidef
  A_nonneg : ∀x,0≤D.A x
  P_nonneg : ∀x y,0≤D.P x y
  K_le : ∀x y,D.K x y≤D.P x y

end KuramotoCore.Round12.Hull
end
