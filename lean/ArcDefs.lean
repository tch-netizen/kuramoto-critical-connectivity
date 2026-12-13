import QuarticMean

noncomputable section
namespace KuramotoCore.Round12.Arc

def measure {n : ℕ} (f : Fin n → ℝ) := 4*Quartic.av f

structure Point where
  i : Fin 4
  u : ℝ
  x : ℝ

structure Point.Valid (P : Point) : Prop where
  pos : 0<P.u
  circ : P.u^2+P.x^2=1
  sector : |P.x|≤P.u

def c : ℝ := 7/5
def a : ℝ := 2+c^2
def rho : ℝ := 16/5
def p : ℝ := 6

def C (r : Fin 4) : ℝ := ![1,0,-1,0] r
def S (r : Fin 4) : ℝ := ![0,1,0,-1] r
def alt (r : Fin 4) : ℝ := ![1,-1,1,-1] r

def M (i j : Fin 4) : ℝ := ![a,-2*c,0,-2*c] (j-i)
def proj (i j : Fin 4) : ℝ := C (j-i)/(2*a)+alt (j-i)/(4*(a+4*c))

def Point.z (P : Point) := P.x/P.u
def Point.D (P : Point) := P.u*P.x^2
def Point.N (P : Point) := 1/(P.u*(1+P.u))
def Point.phi (P : Point) := P.z*(2*P.u+1/(1+P.u))
def Point.b (P : Point) := -(5/3)*P.z
def Point.Q (P : Point) := a-(2/3)*P.z^2
def Point.ap (P : Point) := P.Q+2*c+rho
def Point.am (P : Point) := P.Q+2*c-rho
def Point.price (P : Point) := p*P.D
def Point.H (P : Point) := 2*P.z-(8/3)*P.z^3*P.u^2+(24/25)*P.z^3*P.u^4
def Point.Z (P : Point) (k : Fin 4) : ℝ :=
  ![2*(1+c^2)*P.z,-P.Q+2-4*c*P.z+P.ap/2,-P.b,P.Q-2-4*c*P.z-P.ap/2] (k-P.i)

def Point.cost (P : Point) (μ q1 q2 : ℝ) :=
  P.Q-2*c*(4*μ-1)+rho*(3-4*μ)+q2*P.am+2*q1*(P.ap+2*P.b^2/9)

def FCos (i : Fin 4) (P : Point) := C (P.i-i)*P.u-S (P.i-i)*P.x
def FSin (i : Fin 4) (P : Point) := S (P.i-i)*P.u+C (P.i-i)*P.x

def F (μ : ℝ) (P Q : Point) :=
  (P.Q+2*c+3*rho)/4-μ*p+P.ap*FCos P.i Q/2-P.b*FSin P.i Q+
    P.am*(2*(FCos P.i Q)^2-1)/4

def Point.fx (P : Point) := P.u^2
def Point.fy (P : Point) := c*P.u*P.x
def jump (P Q : Point) :=
  (P.fx-(C (Q.i-P.i)*Q.fx-S (Q.i-P.i)*Q.fy))^2+
  (P.fy-(S (Q.i-P.i)*Q.fx+C (Q.i-P.i)*Q.fy))^2

def K (P Q : Point) :=
  (C (Q.i-P.i)*(P.u*Q.u+P.x*Q.x)+S (Q.i-P.i)*(P.x*Q.u-P.u*Q.x))*jump P Q+
  (C (Q.i-P.i)*(P.x*Q.u-P.u*Q.x)-S (Q.i-P.i)*(P.u*Q.u+P.x*Q.x))*(P.H-Q.H)

def ideal (P Q : Point) : ℝ := if Q.i-P.i=2 then 0 else 1
def sign (P Q : Point) := 2*ideal P Q-1
def charged (P Q : Point) := K P Q + P.price + Q.price
def J (μ : ℝ) (P Q : Point) := ideal P Q * charged P Q-μ*(P.price+Q.price)

def B0 (P Q : Point) :=
  if Q.i-P.i=0 then -P.N*Q.Q-Q.N*P.Q-2*(1+c^2)*(1+P.z*Q.z)
  else if Q.i-P.i=2 then 0
  else P.N*(2*c-S (Q.i-P.i)*Q.b)+(2*c+S (Q.i-P.i)*P.b)*Q.N+4*c*(1+P.z*Q.z)

def B (P Q : Point) :=
  B0 P Q+alt (Q.i-P.i)*(P.am/Q.u+Q.am/P.u)/2+
    C (Q.i-P.i)*(P.ap*Q.N+Q.ap*P.N)/2+S (Q.i-P.i)*(Q.b*P.N-P.b*Q.N)

def bil (m : Fin 4 → Fin 4 → ℝ) (s t : Fin 4 → ℝ) :=
  ∑i,∑j,s i*m i j*t j

def A (μ q1 q2 v : ℝ) (P Q : Point) :=
  B P Q+bil proj P.Z Q.Z/2+(4*c-a)*P.phi*Q.phi/2+
  (P.phi*(∑k,Q.Z k)+Q.phi*(∑k,P.Z k))/4+
  (P.cost μ q1 q2*Q.u+P.u*Q.cost μ q1 q2)/v+2*alt (Q.i-P.i)

end KuramotoCore.Round12.Arc
end
