import GaugeQuarticCompress
import GaugeQuarticPairForm

namespace KuramotoCore.Round12.Quartic.Gauge.Fast.Wide

/-- One input word stores a sequence of signed coefficients together with
their frequency positions. Higher unused bits are ignored. -/
abbrev Word := ℕ × ℕ

def digit (n : ℕ) : ℤ := ((n % 1208925819614629174706176 : ℕ) : ℤ) - 604462909807314587353088

def pos (n : ℕ) : ℕ := n / 1208925819614629174706176 % 128

def step (n : ℕ) := n / 154742504910672534362390528

def loc (i : ℕ) := i%17 + 33*(i/17%4)

def radix : ℤ := 6277101735386680763835789423207666416102355444464034512896

def packAux : ℕ → ℕ → ℤ × ℤ
  | 0,_ => (0,0)
  | k+1,n =>
    let p := loc (pos n)
    let z := digit n
    let t := packAux k (step n)
    (z*radix^p + t.1, z*radix^(115-p) + t.2)

def pack (u : Word) := packAux u.1 u.2

def dotPack : List (ℤ × ℤ) → List (ℤ × ℤ) → ℤ
  | x::l,y::m => x.1*y.2 + dotPack l m
  | _,_ => 0

def paired (x y : List Word) := dotPack (x.map pack) (y.map pack)

end KuramotoCore.Round12.Quartic.Gauge.Fast.Wide
