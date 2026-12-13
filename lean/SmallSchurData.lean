import SmallSchurGate

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

/-- Integer data for an exact rank-three sum of squares.
    The trial matrix is first reduced by 0.04 times the identity.
    M is a certified lower approximation to the resulting form. -/
structure SchurData where
  den : ℕ
  M : Fin 4 → Fin 4 → ℤ
  P : Fin 4 → Fin 4 → ℤ
  Q : Fin 4 → ℤ
  g : ℤ

structure SchurGram where
  d : ℕ
  w : Fin 3 → ℤ
  X : Fin 3 → Fin 4 → ℤ
  Y : Fin 3 → Fin 4 → ℤ

namespace SchurData

variable (a : SchurData)

def matrix : Rates := fun i j=>(a.M i j:ℝ)/a.den
def proj : Rates := fun i j=>(a.P i j:ℝ)/a.den
def q : Four := fun i=>(a.Q i:ℝ)/a.den
def gamma : ℝ := (a.g:ℝ)/a.den
def Square (c : SchurGram) : Prop :=
  0<a.den ∧ 0<c.d ∧ (∀k,0≤c.w k) ∧ (∀i j,a.P i j=a.P j i) ∧
  (∀i j,∑k,c.w k*c.X k i*c.X k j=(c.d:ℤ)*(a.M i j-a.g)) ∧
  (∀i j,∑k,c.w k*c.X k i*c.Y k j=(c.d:ℤ)*(a.Q j-(if i=j then (a.den:ℤ) else 0))) ∧
  ∀i j,∑k,c.w k*c.Y k i*c.Y k j=(c.d:ℤ)*a.P i j

instance (c : SchurGram) : Decidable (a.Square c) := by unfold Square; infer_instance

theorem symmetric {c : SchurGram} (h : a.Square c) (i j : Fin 4) :
    a.proj i j=a.proj j i := by
  unfold proj
  rw [h.2.2.2.1 i j]

end SchurData

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.SchurData.symmetric
