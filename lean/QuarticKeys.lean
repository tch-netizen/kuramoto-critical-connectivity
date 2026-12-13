import KuramotoCore

open scoped BigOperators
namespace KuramotoCore.Round12.Quartic

abbrev Raw := Bool × ℤ × ℤ × ℤ
abbrev Key := Bool × ℤ × ℤ × ℤ × ℤ
abbrev Form := List (ℤ × Raw)

def rawKey : Raw → Key
  | (e,i,j,f) => (e,-2*i,2*j,i-j+f,i-j-f)

def negKey : Key → Key
  | (e,a,b,c,d) => (e,-a,-b,-c,-d)

def leftKey : Key → Key
  | (e,a,b,c,d) => if a≤b then (e,a,b,c,d) else (e,b,a,c,d)

def midKey : Key → Key
  | (e,a,b,c,d) => if c≤d then (e,a,b,c,d) else (e,a,b,d,c)

def crossKey : Key → Key
  | (e,a,b,c,d) => if e || decide (b≤c) then (e,a,b,c,d) else (e,a,c,b,d)

def sortKey (k : Key) : Key :=
  crossKey (midKey (leftKey (crossKey (midKey (leftKey k)))))

def keyLe : Key → Key → Bool
  | (_,a,b,c,d),(_,w,x,y,z) =>
    if a != w then decide (a<w)
    else if b != x then decide (b<x)
    else if c != y then decide (c<y)
    else decide (d≤z)

def normalize (r : Raw) : Key :=
  let k := rawKey r
  let s := sortKey k
  let t := sortKey (negKey k)
  if keyLe s t then s else t

def norm : Raw → Key := normalize

end KuramotoCore.Round12.Quartic
