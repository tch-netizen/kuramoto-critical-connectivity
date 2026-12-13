import SmallSignCoeff

namespace KuramotoCore.Round12.SmallSign
noncomputable section

def Terms.shift (w : Coeff) (p q : Poly Coeff) (l : Terms Coeff) : Terms Coeff :=
  l.map fun t=>(w*t.1,p*t.2.1,q*t.2.2)

def Terms.flip (l : Terms Coeff) : Terms Coeff :=
  l.map fun t=>(t.1,t.2.2,t.2.1)

@[simp] theorem Terms.eval_shift (w : Coeff) (p q : Poly Coeff) (l : Terms Coeff) (x y : ℝ) :
    evalTerms Coeff.val x y (Terms.shift w p q l)=
      w.val*p.eval Coeff.val x*q.eval Coeff.val y*evalTerms Coeff.val x y l := by
  induction l with
  | nil => simp [Terms.shift]
  | cons t l ih =>
    obtain ⟨a,f,g⟩ := t
    change evalTerms Coeff.val x y ((w*a,p*f,q*g)::Terms.shift w p q l)=_
    rw [evalTerms_cons,ih,evalTerms_cons,Coeff.val_mul,Poly.eval_mul,Poly.eval_mul]
    ring

@[simp] theorem Terms.eval_flip (l : Terms Coeff) (x y : ℝ) :
    evalTerms Coeff.val x y (Terms.flip l)=evalTerms Coeff.val y x l := by
  induction l with
  | nil => simp [Terms.flip]
  | cons t l ih =>
    obtain ⟨a,f,g⟩ := t
    change evalTerms Coeff.val x y ((a,g,f)::Terms.flip l)=_
    rw [evalTerms_cons,ih,evalTerms_cons]
    ring

end

#print axioms Terms.shift
#print axioms Terms.flip
#print axioms Terms.eval_shift
#print axioms Terms.eval_flip

end KuramotoCore.Round12.SmallSign
