import SmallArcOverlay

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc
open Current (Four)

structure Trial where
  wx : ℝ
  wy : ℝ
  kx : Four
  ky : Four
  right : Point → ℝ
  left : Point → ℝ
  B : Point → ℝ
  E : Point → ℝ
  cap : Point → Four
  proj : Rates
  q : Four
  gamma : ℝ
  beta : ℝ
  delta : ℝ

abbrev Vec := ℝ × ℝ
def basis (i : Fin 4) : Vec := (C i,S i)
def step (i : Fin 4) : Vec := basis (i+1)-basis i
def modeP (i : Fin 4) : ℝ := ![1,-1,0,-1] i
def modeC (i : Fin 4) : ℝ := ![0,1,0,-1] i

namespace Trial
variable (t : Trial)

def dot (a b : Vec) := t.wx*a.1*b.1+t.wy*a.2*b.2
def weight (i : Fin 4) := t.dot (basis i) (basis i)
def k (i : Fin 4) : Vec := (t.kx i,t.ky i)
def a (i : Fin 4) := 2+t.dot (t.k i) (t.k i)
def gR (i : Fin 4) := t.dot (step i) (t.k i)
def gL (i : Fin 4) := t.dot (step (i+3)) (t.k i)
def G (i : Fin 4) := t.gR i+t.gL (i+1)
def Gmat (i j : Fin 4) :=
  if i=j then t.a i else if i+1=j then -t.G i else if j+1=i then -t.G j else 0

def b (U : Point) := (t.left U-t.right U)/2
def p (U : Point) := t.gR U.i+t.gL U.i+(t.right U+t.left U)/2
def Q (U : Point) := t.a U.i+t.weight (U.i+1)*U.z^2+t.b U*U.z
def I (U : Point) := 2*t.weight U.i*U.z-t.b U-2*t.dot (basis U.i) (t.k U.i)
def r (U : Point) := basis U.i+U.z • t.k U.i
def T (U : Point) := t.k U.i-U.z • basis U.i
def f (U : Point) := U.u^2 • t.r U
def force (U : Point) := 2*U.z+U.z^2*(-t.I U*U.u^2+U.z*t.dot (t.T U) (t.T U)*U.u^4)

def field : Field where
  price U := t.p U*U.D
  force := t.force
  dist U W := t.dot (t.f U-t.f W) (t.f U-t.f W)

def body (m : Four) (U : Point) := m U.i*(t.Q U+t.p U)-L*t.p U+
  m (U.i+1)*t.right U+m (U.i+3)*t.left U

def coeff (U : Point) (j : Fin 4) : ℝ :=
  ![t.Q U+t.p U,t.right U,0,t.left U] (j-U.i)

def vec (U : Point) (j : Fin 4) : ℝ :=
  ![t.I U+2*t.dot (t.k U.i) (t.r U),
    -t.Q U-2*t.dot (step U.i) (t.r U)-2*t.dot (t.k (U.i+1)) (t.T U),
    0,
    t.Q U-2*t.dot (step (U.i+3)) (t.r U)+2*t.dot (t.k (U.i+3)) (t.T U)] (j-U.i)

def D0 (U W : Point) : ℝ :=
  ![-U.N*t.Q W-t.dot (t.r U) (t.r W)-t.dot (t.T U) (t.T W),
    -t.I U*W.N+2*(W.N*t.dot (step U.i) (t.T U)+U.N*t.dot (step U.i) (t.T W))+
      2*(t.dot (t.T U) (t.r W)-t.dot (t.r U) (t.T W)),
    0,t.I U*W.N] (W.i-U.i)

def correction (U W : Point) :=
  bil t.proj (t.vec U) (t.vec W)/2+
  U.phi*dotProduct t.q (t.vec W)+W.phi*dotProduct t.q (t.vec U)-
  2*t.gamma*U.phi*W.phi

def modes (U W : Point) :=
  t.beta*modeP U.i*modeP W.i+t.delta*modeC U.i*modeC W.i

def directed (U W : Point) := t.D0 U W+t.cap U W.i*W.N
def kernel (U W : Point) := t.directed U W+t.directed W U+t.correction U W+
  t.modes U W-(t.E U*W.u+U.u*t.E W)/vCap

def payment (U W : Point) :=
  -(U.D*W.D*t.kernel U W)+(U.D*t.B U+W.D*t.B W)/totalCap

def cost (m : Four) (U : Point) := t.body m U+t.B U+t.E U

def prices (η : Point → Rates) : Prices := ⟨η,t.cap⟩

def Sane : Prop :=
  0≤t.wx ∧ 0≤t.wy ∧ t.wx+t.wy=2 ∧ 0≤t.beta ∧ 0≤t.delta ∧
    ∀U : Point,U.Valid → 0≤t.p U ∧ 0≤t.B U ∧ 0≤t.E U

end Trial
end KuramotoCore.Round12.SmallArc
end
