import HullDefs

noncomputable section
namespace KuramotoCore.Round12.Hull.Bridge
open Real

/-- Integer caps and density in millionths. The two endpoints correspond to
R = 1 at false and R = 9/10 at true. The four weights select the two fields
and their respective reflections. -/
structure Plan where
  density : ℤ
  axis : Bool → ℤ
  diag : Bool → ℤ
  joint : Bool → ℤ
  weight : Bool → Fin 8 → Fin 4 → ℤ

def line (t a b : ℝ) := (1-t)*a+t*b
def cap (u : Bool → ℤ) (t : ℝ) := line t (u false/1000000) (u true/1000000)
def Plan.μ (p : Plan) : ℝ := (p.density:ℝ)/1000000

/-- Integer moment coordinates in units of 1/2000000. -/
def Plan.vx (p : Plan) (r : Bool) : Fin 8 → ℤ :=
  ![0,0,p.diag r,p.diag r,2*p.axis r,2*p.axis r,2*p.axis r,2*p.axis r]
def Plan.vy (p : Plan) (r : Bool) : Fin 8 → ℤ :=
  ![0,0,p.diag r,p.diag r,0,0,2*(p.diag r-p.axis r),2*(p.diag r-p.axis r)]
def Plan.vz (p : Plan) (r : Bool) : Fin 8 → ℤ :=
  let a := p.axis r
  let b := p.diag r
  let c := p.joint r
  ![-2*c,2*c,8*b-2*c,2*c-8*b,6*a-2*c,2*c-10*a,10*b-4*a-2*c,2*c-4*a-6*b]
def vr (r : Bool) : ℤ := if r then 1800000 else 2000000

def coord (u : Bool → Fin 8 → ℤ) (t : ℝ) (i : Fin 8) : ℝ :=
  line t (u false i/2000000) (u true i/2000000)
structure Coords (p : Plan) (t : ℝ) (w : Fin 8 → ℝ) (X Y Z : ℝ) : Prop where
  pos : ∀ i,0≤w i
  total : ∑i,w i=1
  first : ∑i,w i*coord p.vx t i=X
  second : ∑i,w i*coord p.vy t i=Y
  third : ∑i,w i*coord p.vz t i=Z

def blend (p : Plan) (A B : Data) (r : Bool) (i : Fin 8) (X Y Z R x : ℝ) : ℝ :=
  p.weight r i 0*A.row p.μ X Y Z R x +
  p.weight r i 1*A.row p.μ Y X (-Z) R (π/2-x) +
  p.weight r i 2*B.row p.μ X Y Z R x +
  p.weight r i 3*B.row p.μ Y X (-Z) R (π/2-x)

def vertex (p : Plan) (A B : Data) (r s : Bool) (i j : Fin 8) (x : ℝ) : ℝ :=
  blend p A B r i (p.vx s j/2000000) (p.vy s j/2000000) (p.vz s j/2000000) (vr s/2000000) x

def face (p : Plan) (A B : Data) (r s : Bool) (i j : Fin 8) (x : ℝ) : ℝ :=
  vertex p A B r s i j x + vertex p A B r s j i x

/-- Bernstein coefficients in t and symmetric coefficients in the weights. -/
def Rows (p : Plan) (A B : Data) : Prop :=
  ∀ (i j : Fin 8) (x : ℝ),
    0<face p A B false false i j x ∧
    0<face p A B true true i j x ∧
    0<face p A B false true i j x + face p A B true false i j x

#print axioms Plan
#print axioms line
#print axioms cap
#print axioms Plan.μ
#print axioms Plan.vx
#print axioms Plan.vy
#print axioms Plan.vz
#print axioms vr
#print axioms coord
#print axioms Coords
#print axioms blend
#print axioms vertex
#print axioms face
#print axioms Rows

end KuramotoCore.Round12.Hull.Bridge
end
