import SmallSignFastDefs

namespace KuramotoCore.Round12.SmallSign.Fast
abbrev U := Fin 21
abbrev Vec := U → ℕ
def uw (a : Vec) := ∑i,a i*B^i.val
def um (a : Vec) := ∑i,a i
def Limited (a : Vec) (d : ℕ) := ∀i : U,d < i.val → a i=0

def conv (a b : Vec) (k : U) :=
  ∑i : U,∑j : U,if i.val+j.val=k.val then a i*b j else 0

#print axioms U
#print axioms Vec
#print axioms uw
#print axioms um
#print axioms Limited
#print axioms conv

end KuramotoCore.Round12.SmallSign.Fast
