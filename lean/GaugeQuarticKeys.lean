import QuarticKeys

namespace KuramotoCore.Round12.Quartic.Gauge

/-- The amplitudes for +4 and −4 agree in the real fourth-order gauge.
Quartic.Key stores doubled frequencies. -/
def fourth (a : ℤ) : ℤ := if a = -8 then 8 else a

def chooseFourth : Key → Key
  | (e,a,b,c,d) => (e,fourth a,fourth b,if e then c else fourth c,if e then d else fourth d)

def normKey (k : Key) : Key :=
  let s := sortKey (chooseFourth k)
  let t := sortKey (chooseFourth (negKey k))
  if keyLe s t then s else t

abbrev KeyForm := List (ℤ × Key)

def coeff (hi second den a : ℤ) : ℤ :=
  if |a|=2 then hi else if |a|=4 then second else den

def factor (hi second den : ℤ) : Key → ℤ
  | (e,a,b,c,d) => coeff hi second den a * coeff hi second den b *
      (if e then den*den else coeff hi second den c * coeff hi second den d)

end KuramotoCore.Round12.Quartic.Gauge
