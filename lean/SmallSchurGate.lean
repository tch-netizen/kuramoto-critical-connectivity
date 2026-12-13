import SmallArcOverlay

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

def SchurPass (G P : Rates) (q : Four) (γ : ℝ) : Prop :=
  ∀s z : Four, dotProduct s z - Arc.bil G s s + 4/100*sumSq s ≤
    Arc.bil P z z/4 + (∑i,s i)*dotProduct q z - γ*(∑i,s i)^2

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.SchurPass
