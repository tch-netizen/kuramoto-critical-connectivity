import ArcRadix

namespace KuramotoCore.Round12.RaySign
open Arc.Digits

/-- Each packed number contains a 25 by 25 array of unsigned 240-bit digits. -/
def K : ℕ := 240
def B : ℕ := 1 <<< K
def stride (x : Bool) : ℕ := if x then K else 25*K
def low (d : ℕ) : ℕ := (1 <<< d)-1
def repeatBlock (d n : ℕ) : ℕ := low (d*n) / low d
def units : ℕ := repeatBlock K 625
def prefixMask (x : Bool) (n : ℕ) : ℕ :=
  if x then low (K*n) * repeatBlock (25*K) 25 else low (25*K*n)
def suffixMask (x : Bool) (n : ℕ) : ℕ := low (K*625)-prefixMask x n

/-- Divide every coefficient by 2^d, rounding down the positive channel
and rounding up the negative channel. -/
def shrink (d : ℕ) (neg : Bool) (v : ℕ) : ℕ :=
  let w := if neg then v+units*low d else v
  (w >>> d) &&& (units*low (K-d))

def init (x neg : Bool) (u : ℕ) : ℕ → ℕ
  | 0 => u
  | i+1 =>
    let v := init x neg u i
    let w := v &&& prefixMask x (i+1)
    let a := w*50000
    shrink 16 neg (a+(a <<< stride x)+(v-w)*20711)

def start (neg : Bool) (u : ℕ) : ℕ :=
  init false neg (init true neg (u <<< 24) 24) 24

def split (x left : Bool) (u : ℕ) : ℕ → ℕ
  | 0 => u
  | i+1 =>
    let v := split x left u i
    if left then
      let w := v &&& prefixMask x (i+1)
      v+w+(w <<< stride x)
    else
      let w := v &&& suffixMask x (24-i)
      v+w+(w >>> stride x)

def child (x left neg : Bool) (u : ℕ) : ℕ :=
  shrink 24 neg (split x left u 24)

def guard (v : ℕ) : Bool :=
  (v &&& ((units*low 50) <<< (K-50))) == 0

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

def check (c : Cert) (e : E) : Bool :=
  let a := E.channels 1 1 e
  let b := E.channels B 1 e
  let d := E.channels 1 B e
  let q := E.channels B (B^25) e
  decide (a.1<2^125) && decide (a.2<2^125) &&
    decide (b.1<B^25) && decide (b.2<B^25) && decide (d.1<B^25) && decide (d.2<B^25) &&
    walk c (start false q.1) (start true q.2)

#print axioms K
#print axioms B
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
#print axioms check

end KuramotoCore.Round12.RaySign
