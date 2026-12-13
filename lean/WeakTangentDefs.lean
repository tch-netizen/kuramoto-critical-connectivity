import RootCriticalAliases

open scoped BigOperators
noncomputable section
namespace KuramotoCore.QuarterKernel.WeakTangent

def d : ℝ := criticalD
def c : ℝ := 1-d
def w : ℝ := criticalV
def A : ℝ := criticalA/criticalB
def P : ℝ := A+1
def K0 : ℝ := criticalK0
def K1 : ℝ := criticalK1
def KC : ℝ := criticalKC
def K2 : ℝ := criticalK2

def kCos : Fin 4 → ℝ := ![0,-KC,0,KC]
def kSin : Fin 4 → ℝ := ![K0,-K1,-K2,-K1]
def normK (i : Fin 4) : ℝ := A*(kCos i)^2+(kSin i)^2
def a (i : Fin 4) : ℝ := P+normK i
def jumpK (i : Fin 4) (x y : ℝ) : ℝ :=
  A*(kCos i*x-kCos (i+1)*y)^2+(kSin i*x-kSin (i+1)*y)^2

def g0 : ℝ := K0
def g1 : ℝ := A*KC-K1
def g1p : ℝ := A*KC+K1
def g2 : ℝ := K2
def G : ℝ := g0+g1
def Gp : ℝ := g2+g1p
def gR : Fin 4 → ℝ := ![g0,g1p,g2,g1]
def gL : Fin 4 → ℝ := ![g0,g1,g2,g1p]

def H (i : Fin 4) (x y : ℝ) : ℝ := (x-y)*(P*(x-y)^2/3+jumpK i x y)
def J (i : Fin 4) : ℝ :=
  if i=0 then H 0 1 (-1/w)-(P/3+normK 1)/w^3 else P/3+normK i
def cubic (i : Fin 4) (x y : ℝ) : ℝ := H i x y-J i*x^3+J (i+1)*y^3

def mStar (i : Fin 4) : ℝ := if i=2 then criticalD else 1
def delta (m : Fin 4→ℝ) (i : Fin 4) : ℝ := m i-mStar i
def shift (m : Fin 4→ℝ) : ℝ :=
  max (max |delta m 0| |delta m 1|) (max |delta m 2| |delta m 3|)
def D (m : Fin 4→ℝ) (i : Fin 4) : ℝ := 2-d-m (i+2)
def price0 : ℝ := 2*g0+G/w
def price1 : ℝ := 2*g1+G*w
def basePrice : Fin 4→ℝ := ![price0,price1,11,price1]
def baseCost (m : Fin 4→ℝ) (i : Fin 4) : ℝ :=
  a i*m i-2*(gR i*m (i+1)+gL i*m (i+3))+basePrice i*D m i
def T (m : Fin 4→ℝ) : ℝ :=
  (w^2*baseCost m 0+baseCost m 1+baseCost m 3)/(w^2+2)
def faceShift (m : Fin 4→ℝ) (i : Fin 4) : ℝ := (T m-baseCost m i)/c
def ell (m : Fin 4→ℝ) (i : Fin 4) : ℝ :=
  if i=0 then (faceShift m 1-faceShift m 3)/(2*w^2) else 0
def price (m : Fin 4→ℝ) : Fin 4→ℝ :=
  ![price0-(faceShift m 1+faceShift m 3)/(2*w^2),
    price1+faceShift m 1,11,price1+faceShift m 3]
def mult (m : Fin 4→ℝ) (i : Fin 4) (x : ℝ) : ℝ := P*x+ell m i*x^2+J i*x^3
def cost (m : Fin 4→ℝ) (i : Fin 4) : ℝ :=
  a i*m i-2*(gR i*m (i+1)+gL i*m (i+3))-ell m i*(m (i+1)-m (i+3))+price m i*D m i

end KuramotoCore.QuarterKernel.WeakTangent
end
