import QuarticAggregationDefs

namespace KuramotoCore.Round12.Quartic

/-- A small numeric bucket for sparse accumulation. Collisions only
alter the shape of the tree. An exact key comparison decides every merge. -/
def bucket : Key → ℤ
  | (e,a,b,c,d) => (421*a+173*b+617*c+29*d+(if e then 5 else 0)) % 1021

inductive Table where
  | empty
  | node (tag : ℤ) (key : Key) (coeff : ℤ) (left right : Table)

def Table.insert (tag : ℤ) (key : Key) (coeff : ℤ) : Table → Table
  | .empty => .node tag key coeff .empty .empty
  | .node p k z l r =>
    if tag < p then .node p k z (insert tag key coeff l) r
    else if tag > p then .node p k z l (insert tag key coeff r)
    else if key == k then .node p k (coeff+z) l r
    else .node p k z l (insert tag key coeff r)

def Table.add (x : ℤ × Raw) (m : Table) : Table :=
  let k := norm x.2
  insert (bucket k) k x.1 m

def Table.ofForm : Form → Table
  | [] => .empty
  | x::l => Table.add x (ofForm l)

def score (k : Key) (z : ℤ) : ℤ := if k == (false,0,0,0,0) then z else |z|

def Table.upper : Table → ℤ
  | .empty => 0
  | .node _ k z l r => score k z + upper l + upper r

def check (l : Form) : Bool := decide ((Table.ofForm l).upper < 0)

end KuramotoCore.Round12.Quartic
