import SmallSignDefs

namespace KuramotoCore.Round12.SmallSign


/-- Each packed number contains a 41 by 21 array of unsigned 400-bit digits. -/
def K : ℕ := 400
def B : ℕ := 1 <<< K
def deg (x : Bool) : ℕ := if x then 40 else 20
def stride (x : Bool) : ℕ := if x then K else 41*K
def low (d : ℕ) : ℕ := (1 <<< d)-1
def repeatBlock (d n : ℕ) : ℕ := low (d*n) / low d
def units : ℕ := repeatBlock K 861
def prefixMask (x : Bool) (n : ℕ) : ℕ :=
  if x then low (K*n) * repeatBlock (41*K) 21 else low (41*K*n)
def suffixMask (x : Bool) (n : ℕ) : ℕ := low (K*861)-prefixMask x n

/-- Divide every coefficient by 2^d, rounding down the positive channel
and rounding up the negative channel. -/
def shrink (d : ℕ) (neg : Bool) (v : ℕ) : ℕ :=
  let w := if neg then v+units*low d else v
  (w >>> d) &&& (units*low (K-d))

def init (x : Bool) (u : ℕ) : ℕ → ℕ
  | 0 => u
  | i+1 =>
    let v := init x u i
    let w := v &&& prefixMask x (i+1)
    v+(w <<< stride x)

def start (u : ℕ) := init false (init true u 40) 20

def split (x left : Bool) (u : ℕ) : ℕ → ℕ
  | 0 => u
  | i+1 =>
    let v := split x left u i
    if left then
      let w := v &&& prefixMask x (i+1)
      v+w+(w <<< stride x)
    else
      let w := v &&& suffixMask x (deg x-i)
      v+w+(w >>> stride x)

def child (x left neg : Bool) (u : ℕ) : ℕ :=
  shrink (deg x) neg (split x left u (deg x))

def guard (v : ℕ) : Bool :=
  (v &&& ((units*low 80) <<< (K-80))) == 0

def signBit : ℕ := units <<< (K-1)
def sign (u v : ℕ) : Bool :=
  ((u+signBit-v) &&& signBit) == signBit

inductive Cert where
  | leaf
  | node (x : Bool) (left right : Cert)

def walk : Cert → ℕ → ℕ → Bool
  | .leaf,u,v => guard u && guard v && sign u v
  | .node x a b,u,v => guard u && guard v &&
      walk a (child x true false u) (child x true true v) &&
      walk b (child x false false u) (child x false true v)

def walkTwo : Cert → ℕ → ℕ → ℕ → ℕ → Bool
  | .leaf,u,v,a,b => guard u && guard v && guard a && guard b && (sign u v || sign a b)
  | .node x l r,u,v,a,b => guard u && guard v && guard a && guard b &&
      walkTwo l (child x true false u) (child x true true v)
        (child x true false a) (child x true true b) &&
      walkTwo r (child x false false u) (child x false true v)
        (child x false false a) (child x false true b)

#print axioms K
#print axioms B
#print axioms deg
#print axioms stride
#print axioms low
#print axioms repeatBlock
#print axioms units
#print axioms prefixMask
#print axioms suffixMask
#print axioms shrink
#print axioms init
#print axioms start
#print axioms split
#print axioms child
#print axioms guard
#print axioms signBit
#print axioms sign
#print axioms Cert
#print axioms walk
#print axioms walkTwo

end KuramotoCore.Round12.SmallSign
