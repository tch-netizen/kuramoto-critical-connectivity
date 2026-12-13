import QuarticGramDefs

open scoped BigOperators
namespace KuramotoCore.Round12.Quartic

def scale : ℤ := 10000000000000000
def density : ℤ := 6929000000000000
def signed (s : Bool) (r : ℤ) : ℤ := if s then r else -r

def maskForm (edge : Bool) (i j f r : ℤ) : Form :=
  if edge then [(r,true,i,j,f)] else [(r,false,i,j,f),(-r,true,i,j,f)]

def pairForm (edge s u : Bool) (i j : ℤ × ℤ) (r : ℤ) : Form :=
  let z := scale*r
  maskForm edge i.1 j.1 (i.2-j.2) z ++
  maskForm edge i.1 (-j.1) (i.2-j.2) (signed s z) ++
  maskForm edge i.1 j.1 (i.2+j.2) (signed u z) ++
  maskForm edge i.1 (-j.1) (i.2+j.2) (signed s (signed u z))

def degreeForm (s : Bool) (i j r : ℤ) : Form :=
  [(scale*r,true,i,j,i-j),(-density*r,false,i,j,i-j),
    (scale*signed s r,true,i,-j,i+j),(-density*signed s r,false,i,-j,i+j)]

/-- bound is scale times the squared endpoint of the magnitude interval. -/
def locForm (high edge : Bool) (k bound : ℤ) (i j r : ℤ) : Form :=
  let z := signed high r
  maskForm edge 0 0 (2*(i-j)) (bound*z) ++
  maskForm edge k k (2*(i-j)) (-scale*z)

def hessForm (h : ℤ) (i j r : ℤ) : Form :=
  [(scale*r,true,i,j,i-j-2),(-scale*r,true,i,j,i+j+2*h-2),
    (scale*r,true,i,j,i-j+2),(-scale*r,true,i,j,i+j+2*h+2)]

def prodForm (h : ℤ) (i j r : ℤ) : Form :=
  [(scale*r,false,i,j,i+j+2*h)]

end KuramotoCore.Round12.Quartic
