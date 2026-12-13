import SmallSignFastDefs
import SmallArcPairTerms
import SmallModelPack

namespace KuramotoCore.Round12.SmallSign
namespace Fast

open SmallArc
noncomputable section

def Lower (l : Terms Coeff) :=
  ∃ t u : Cert, check .forward l 4 t ∧ check .reverse l 4 u

def Upper (a : Model) (i j : Tag) (l : Terms Coeff) :=
  (∃ t, check .plain l 0 t) ∨
  (j.1-i.1 ≠ 2 ∧ ∃ t u, check .forward l 2 t ∧ check .reverse l 2 u) ∨
  (j.1-i.1 ≠ 2 ∧ i.1=0 ∧ (j.1=1 ∨ j.1=3) ∧ i.2≠j.2 ∧ a.taper 0=true ∧
    ∃ t u, checkCritical l ((2*width)^2*starSteep) iwCoeff t ∧ check .reverse l 2 u)

def Entry (a : Model) (i j : Tag) :=
  Lower (a.pairTerms i j false) ∧ Upper a i j (a.pairTerms i j true)

def Atlas (a : Model) := ∀ i j : Tag, Entry a i j ∨ Entry a j i

end

#print axioms Lower
#print axioms Upper
#print axioms Entry
#print axioms Atlas

end Fast
end KuramotoCore.Round12.SmallSign
