import SmallSignSound

namespace KuramotoCore.Round12.SmallSign
namespace Fast

noncomputable section

/-- A polynomial of degree at most 20 represented by four bunched intervals.
The two pairs enclose the positive and negative contributions separately. -/
structure Blk where
  lo : ℕ
  hi : ℕ
  nl : ℕ
  nh : ℕ
  cap : ℕ
  degree : ℕ
  ok : Bool

def unit : ℕ := 2^90

def smallUnits : ℕ := repeatBlock K 21

def rounded (high : Bool) (v : ℕ) :=
  let w := if high then v+smallUnits*low 90 else v
  (w >>> 90) &&& (smallUnits*low (K-90))

def exactBase (d : ℕ) (v : ℕ) : Blk :=
  ⟨v*unit*B^d,v*unit*B^d,0,0,v*unit,d,decide (d≤20)⟩

def dLo (u : ℕ) : ℕ := u*unit/scale.toNat
def dHi (u : ℕ) : ℕ := (u*unit+(scale.toNat-1))/scale.toNat

def scalar (a : Coeff) : Blk :=
  ⟨dLo (pl a),dHi (ph a),dLo (nl a),dHi (nh a),dHi (ph a)+dHi (nh a),0,true⟩

def Blk.add (a b : Blk) : Blk :=
  ⟨a.lo+b.lo,a.hi+b.hi,a.nl+b.nl,a.nh+b.nh,
    a.cap+b.cap,max a.degree b.degree,a.ok && b.ok⟩

def Blk.neg (a : Blk) : Blk := ⟨a.nl,a.nh,a.lo,a.hi,a.cap,a.degree,a.ok⟩

def Blk.mul (a b : Blk) : Blk :=
  let size := a.cap*b.cap
  let d := a.degree+b.degree
  ⟨rounded false (a.lo*b.lo+a.nl*b.nl),rounded true (a.hi*b.hi+a.nh*b.nh),
    rounded false (a.lo*b.nl+a.nl*b.lo),rounded true (a.hi*b.nh+a.nh*b.hi),
    size/unit+42,d,a.ok && b.ok && decide (d≤20) && decide (size≤2^399)⟩

def Blk.pow (f : Blk) : ℕ → Blk
  | 0 => exactBase 0 1
  | n+1 => f.mul (f.pow n)

def arg := (scalar width).mul (exactBase 1 1)
def qp := (exactBase 0 1).add (arg.pow 2).neg
def qq := (exactBase 0 1).add (arg.pow 2)
def qg := qp.add ((exactBase 0 8).mul arg)

def pad (f b : Blk) (n : ℕ) := if n=0 then f else f.mul (b.pow n)

structure Frac where
  num : Blk
  p : ℕ
  q : ℕ
  g : ℕ

def Frac.den (f : Frac) (x : ℝ) := denP x^f.p*denQ x^f.q*denG x^f.g
def Frac.more (f : Frac) (p q g : ℕ) :=
  pad (pad (pad f.num qp (p-f.p)) qq (q-f.q)) qg (g-f.g)
def Frac.add (f h : Frac) : Frac :=
  let p := max f.p h.p
  let q := max f.q h.q
  let g := max f.g h.g
  ⟨Blk.add (f.more p q g) (h.more p q g),p,q,g⟩
def Frac.neg (f : Frac) : Frac := ⟨Blk.neg f.num,f.p,f.q,f.g⟩
def Frac.mul (f h : Frac) : Frac :=
  ⟨Blk.mul f.num h.num,f.p+h.p,f.q+h.q,f.g+h.g⟩
def Frac.pow (f : Frac) (n : ℕ) : Frac :=
  ⟨Blk.pow f.num n,f.p*n,f.q*n,f.g*n⟩

def compile : Poly Coeff → Frac
  | .var => ⟨exactBase 1 1,0,0,0⟩
  | .invP => ⟨exactBase 0 1,1,0,0⟩
  | .invQ => ⟨exactBase 0 1,0,1,0⟩
  | .invG => ⟨exactBase 0 1,0,0,1⟩
  | .num n => ⟨exactBase 0 n,0,0,0⟩
  | .ofScalar u => ⟨scalar u,0,0,0⟩
  | .add f h => (compile f).add (compile h)
  | .sub f h => (compile f).add (compile h).neg
  | .mul f h => (compile f).mul (compile h)
  | .neg f => (compile f).neg
  | .pow f n => (compile f).pow n

def clear (f : Poly Coeff) := (compile f).more 4 1 4
def fits (f : Poly Coeff) : Bool :=
  let d := compile f
  decide (d.p≤4) && decide (d.q≤1) && decide (d.g≤4) && (clear f).ok


def left (t : Term) := (scalar t.1).mul (clear t.2.1)
def right (t : Term) := clear t.2.2

def expandAux (x w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => expandAux x w n + (w / B^n % B)*x^n

def expand (x w : ℕ) := if x=B then w else expandAux x w 21

def feature (neg : Bool) (x y : ℕ) (l : Terms Coeff) : ℕ :=
  (l.map fun t=>
    let a:=left t
    let b:=right t
    if neg then expand x a.hi*expand y b.nh+expand x a.nh*expand y b.hi
    else expand x a.lo*expand y b.lo+expand x a.nl*expand y b.nl).sum

def sized (l : Terms Coeff) : ℕ :=
  (l.map fun t=>(left t).cap*(right t).cap).sum

def ready (l : Terms Coeff) (k : ℕ) : Bool :=
  (l.all fun t=>fits t.2.1 && fits t.2.2 && (left t).ok && decide ((left t).cap<B) && decide ((right t).cap<B)) &&
    decide (k≤41) && decide (sized l≤2^254)

def first (χ : Mode) (l : Terms Coeff) (k : ℕ) (neg : Bool) : ℕ :=
  (feature neg (baseX χ) (baseY χ) l &&& suffixMask true k)

def check (χ : Mode) (l : Terms Coeff) (k : ℕ) (t : Cert) : Bool :=
  ready l k && walk t (start (first χ l k false)) (start (first χ l k true))

def boost : ℕ := unit^2/(scale.toNat)^2

def checkCritical (l : Terms Coeff) (q m : Coeff) (t : Cert) : Bool :=
  let u := first .forward l 3 false
  let v := first .forward l 3 true
  ready l 3 && sqReady q m && decide (q.box.lo≤10^30) &&
    walkTwo t (start u) (start v) (start (u+boost*sqAdd q)) (start (v+boost*sqSub q))

end

#print axioms Blk
#print axioms unit
#print axioms smallUnits
#print axioms rounded
#print axioms exactBase
#print axioms dLo
#print axioms dHi
#print axioms scalar
#print axioms Blk.add
#print axioms Blk.neg
#print axioms Blk.mul
#print axioms Blk.pow
#print axioms arg
#print axioms qp
#print axioms qq
#print axioms qg
#print axioms pad
#print axioms Frac
#print axioms Frac.den
#print axioms Frac.more
#print axioms Frac.add
#print axioms Frac.neg
#print axioms Frac.mul
#print axioms Frac.pow
#print axioms compile
#print axioms clear
#print axioms fits
#print axioms left
#print axioms right
#print axioms expandAux
#print axioms expand
#print axioms feature
#print axioms sized
#print axioms ready
#print axioms first
#print axioms check
#print axioms boost
#print axioms checkCritical

end Fast
end KuramotoCore.Round12.SmallSign
