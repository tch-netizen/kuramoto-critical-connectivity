import QuarticAggregationDefs

namespace KuramotoCore.Round12.Quartic

/-- Dot product with implicit zeros after the end of either column. -/
def dot : List ℤ → List ℤ → ℤ
  | a::u,b::v => a*b + dot u v
  | _,_ => 0

def gramOff {α : Type} (f : α → α → ℤ → Form) (x : α × List ℤ) :
    List (α × List ℤ) → Form
  | [] => []
  | y::l => f y.1 x.1 (2*dot y.2 x.2) ++ gramOff f x l

/-- The lower triangle of a Gram product is enough for symmetric tests.
Each column carries the corresponding test index. -/
def gram {α : Type} (f : α → α → ℤ → Form) : List (α × List ℤ) → Form
  | [] => []
  | x::l => f x.1 x.1 (dot x.2 x.2) ++ gramOff f x l ++ gram f l

end KuramotoCore.Round12.Quartic
