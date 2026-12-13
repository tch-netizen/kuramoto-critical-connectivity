import SmallSignCoeff

namespace KuramotoCore.Round12.SmallSign

inductive Mode where
  | plain
  | forward
  | reverse

noncomputable section

def Mode.X (χ : Mode) (r s : ℝ) : ℝ :=
  match χ with
  | .reverse => r*s
  | _ => r

def Mode.Y (χ : Mode) (r s : ℝ) : ℝ :=
  match χ with
  | .plain => s
  | .forward => r*s
  | .reverse => r

def radial (χ : Mode) (l : Terms Coeff) (r s : ℝ) :=
  evalTerms Coeff.val (χ.X r s) (χ.Y r s) l

def Vanishes (χ : Mode) (l : Terms Coeff) (k : ℕ) :=
  ∀ s : ℝ, 0≤s → s≤1 → ∃ C : ℝ, 0≤C ∧ ∀ r : ℝ, 0≤r → r≤1 → |radial χ l r s|≤C*r^k

def Critical (l : Terms Coeff) (q m : Coeff) :=
  ∀ s : ℝ, 0≤s → s≤1 → ∃ C : ℝ, 0≤C ∧ ∀ r : ℝ, 0≤r → r≤1 →
    |radial .forward l r s-r^2*(q.val*(s-m.val)^2)|≤C*r^3

theorem Mode.bounds (χ : Mode) {r s : ℝ} (hr : 0≤r) (hr' : r≤1)
    (hs : 0≤s) (hs' : s≤1) :
    0≤χ.X r s ∧ χ.X r s≤1 ∧ 0≤χ.Y r s ∧ χ.Y r s≤1 := by
  have hx := mul_nonneg hr hs
  have hy : r*s≤1 := (mul_le_of_le_one_right hr hs').trans hr'
  cases χ <;> simp only [X,Y] <;> exact ⟨by assumption,by assumption,by assumption,by assumption⟩

end

#print axioms Mode
#print axioms Mode.X
#print axioms Mode.Y
#print axioms radial
#print axioms Vanishes
#print axioms Critical
#print axioms Mode.bounds

end KuramotoCore.Round12.SmallSign
