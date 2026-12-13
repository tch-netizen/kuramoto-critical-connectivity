import SmallModel

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc SmallSign
open Current (Four)

structure Node where
  i : Fin 4
  u : ℝ
  z : ℝ
  p : ℝ
  Q : ℝ
  I : ℝ
  B : ℝ
  E : ℝ
  cap : Four

def chartH (x : ℝ) := 2*(20711/50000*x)/denP x
def chartZ (s : Bool) (x : ℝ) := if s then -chartH x else chartH x
def chartU (x : ℝ) := denP x/denQ x

def Model.node (a : Model) (i : Fin 4) (s : Bool) (x : ℝ) : Node :=
  let h := chartH x
  let z := chartZ s x
  let l := Model.b4 (a.left i s) (Model.tau h)
  let r := Model.b4 (a.right i s) (Model.tau h)
  let b := (l-r)/2
  let t := a.trial
  ⟨i,chartU x,z,t.gR i+t.gL i+(r+l)/2,
    t.a i+t.weight (i+1)*z^2+b*z,2*t.weight i*z-b-2*t.dot (basis i) (t.k i),
    h*Model.b4 (a.B i s) (Model.tau h),
    (if a.taper i then h else 1)*Model.b4 (a.E i s) (Model.tau h),
    fun j=>Model.b1 (a.cap i s j) (Model.tau h)⟩

def Trial.node (t : Trial) (U : Point) : Node :=
  ⟨U.i,U.u,U.z,t.p U,t.Q U,t.I U,t.B U,t.E U,t.cap U⟩

namespace Node
variable (X : Node)

def U := 1+X.z^2
def iu3 := 1/X.u^3
def N := 1/(X.u*(1+X.u))
def phi := X.z*(2*X.u+1/(1+X.u))
def r (t : Trial) := basis X.i+X.z • t.k X.i
def T (t : Trial) := t.k X.i-X.z • basis X.i
def J (t : Trial) := X.z • X.T t

def vec (t : Trial) (j : Fin 4) : ℝ :=
  ![X.I+2*t.dot (t.k X.i) (X.r t),
    -X.Q-2*t.dot (step X.i) (X.r t)-2*t.dot (t.k (X.i+1)) (X.T t),
    0,
    X.Q-2*t.dot (step (X.i+3)) (X.r t)+2*t.dot (t.k (X.i+3)) (X.T t)] (j-X.i)

end Node

namespace Trial
variable (t : Trial) (X Y : Node)

def directN :=
  ![-X.N*Y.Q-t.dot (X.r t) (Y.r t)-t.dot (X.T t) (Y.T t),
    -X.I*Y.N+2*(Y.N*t.dot (step X.i) (X.T t)+X.N*t.dot (step X.i) (Y.T t))+
      2*(t.dot (X.T t) (Y.r t)-t.dot (X.r t) (Y.T t)),
    0,X.I*Y.N] (Y.i-X.i)+X.cap Y.i*Y.N

def correctionN :=
  bil t.proj (X.vec t) (Y.vec t)/2+
  X.phi*dotProduct t.q (Y.vec t)+Y.phi*dotProduct t.q (X.vec t)-
  2*t.gamma*X.phi*Y.phi

def kernelN := t.directN X Y+t.directN Y X+t.correctionN X Y+
  (t.beta*modeP X.i*modeP Y.i+t.delta*modeC X.i*modeC Y.i)-
    (X.E*Y.u+X.u*Y.E)/vCap

def commonN (a : ℝ) :=
  let d := basis X.i-basis Y.i
  (t.dot d d-a)*X.U*Y.U+2*t.dot d (X.J t)*Y.U-2*X.U*t.dot d (Y.J t)-
    2*t.dot (X.J t) (Y.J t)

def straightN :=
  X.z^2*X.Q*Y.U+X.U*(Y.z^2*Y.Q)+X.z^2*X.I*(Y.z*Y.U)+X.z*X.U*(Y.z^2*Y.I)-
    4*(X.z*X.U)*(Y.z*Y.U)+(1+X.z*Y.z)*t.commonN X Y 0

def turnN :=
  X.z^2*X.I*Y.U-X.U*(Y.z^2*Y.I)-X.z^2*X.Q*(Y.z*Y.U)+X.z*X.U*(Y.z^2*Y.Q)+
    (X.z-Y.z)*t.commonN X Y 2

def eqN :=
  -(X.z^2*Y.z^2*(t.kernelN X Y+35/1000))+
    (X.z^2*X.B*Y.iu3+X.iu3*(Y.z^2*Y.B))/totalCap

def rawN :=
  X.z^2*X.p*Y.iu3+X.iu3*(Y.z^2*Y.p)+
    C (Y.i-X.i)*t.straightN X Y+S (Y.i-X.i)*t.turnN X Y

def chargeN :=
  if Y.i-X.i=2 then -t.rawN X Y-79/1000*X.iu3*Y.iu3 else t.rawN X Y

end Trial
end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Model.node
#print axioms KuramotoCore.Round12.SmallArc.Trial.eqN
#print axioms KuramotoCore.Round12.SmallArc.Trial.chargeN
