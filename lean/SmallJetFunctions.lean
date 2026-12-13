import SmallJetScale

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc SmallSign

namespace Jet

open First (constFn arg)

variable {a : Model} {i j : Tag} {x y : ℝ}

def beside (a : Model) (i j : Tag) (x y r : ℝ) :=
  price (ray a i x r) (ray a j y r) (zFac i x r) (zFac j y r)+S (j.1-i.1)*
    turn a.trial (ray a i x r) (ray a j y r) (zFac i x r) (zFac j y r) r

def together (a : Model) (i j : Tag) (x y r : ℝ) :=
  price (ray a i x r) (ray a j y r) (zFac i x r) (zFac j y r)+
    same a.trial (ray a i x r) (ray a j y r) (zFac i x r) (zFac j y r) r

theorem price_first (p : Path a i x) (q : Path a j y) :
    First (fun r=>price (ray a i x r) (ray a j y r) (zFac i x r) (zFac j y r)) :=
  (((p.factor.pow 2).mul p.p).mul q.iu3).add (p.iu3.mul ((q.factor.pow 2).mul q.p))

theorem common_first (p : Path a i x) (q : Path a j y) :
    First (fun r=>common a.trial (ray a i x r) (ray a j y r) (zFac i x r) (zFac j y r) r) := by
  have d := vec_const (basis i.1-basis j.1)
  have h₁ := (((constFn 2).mul p.factor).mul (d.dot a.trial p.T)).mul q.U
  have h₂ := (((constFn 2).mul p.U).mul q.factor).mul (d.dot a.trial q.T)
  have h₃ := ((((constFn 2).mul arg).mul p.factor).mul q.factor).mul (p.T.dot a.trial q.T)
  exact (h₁.sub h₂).sub h₃

theorem beside_first (p : Path a i x) (q : Path a j y) : First (beside a i j x y) := by
  have h₁ := ((p.factor.pow 2).mul p.I).mul q.U
  have h₂ := p.U.mul ((q.factor.pow 2).mul q.I)
  have h₃ := ((arg.mul (p.factor.pow 2)).mul p.Q).mul (q.factor.mul q.U)
  have h₄ := ((arg.mul p.factor).mul p.U).mul ((q.factor.pow 2).mul q.Q)
  have h₅ := (p.factor.sub q.factor).mul (common_first p q)
  exact (price_first p q).add ((constFn (S (j.1-i.1))).mul
    ((((h₁.sub h₂).sub h₃).add h₄).add h₅))

theorem together_first (p : Path a i x) (q : Path a j y) : First (together a i j x y) := by
  have h₁ := ((p.factor.pow 2).mul p.Q).mul q.U
  have h₂ := p.U.mul ((q.factor.pow 2).mul q.Q)
  have h₃ := ((arg.mul (p.factor.pow 2)).mul p.I).mul (q.factor.mul q.U)
  have h₄ := ((arg.mul p.factor).mul p.U).mul ((q.factor.pow 2).mul q.I)
  have h₅ := ((constFn 4).mul (p.factor.mul p.U)).mul (q.factor.mul q.U)
  have h₆ := (constFn 1).add (((arg.pow 2).mul p.factor).mul q.factor)
  have h₇ := (((constFn (-2)).mul p.factor).mul q.factor).mul (p.T.dot a.trial q.T)
  exact (price_first p q).add (((((h₁.add h₂).add h₃).add h₄).sub h₅).add (h₆.mul h₇))

end Jet

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Jet.beside_first
#print axioms KuramotoCore.Round12.SmallArc.Jet.together_first
