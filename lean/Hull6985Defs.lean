import HullDefs

noncomputable section
namespace KuramotoCore.Round12.Hull
open Real

/-- Vertices in units of 1/20000. Each adjacent low/high pair lies over the
same point in the XY plane. -/
def vx6985 : Fin 8 → ℤ := ![0,0,485,485,858,858,858,858]
def vy6985 : Fin 8 → ℤ := ![0,0,485,485,0,0,112,112]
def vz6985 : Fin 8 → ℤ := ![-4580,4580,-700,700,-2006,290,-1446,-46]

/-- Weights on A, its reflection, B, and its reflection, respectively.
The common factor of 10000 is left in the row. -/
def weights6985 : Fin 8 → Fin 4 → ℤ :=
  ![![0,0,0,10000],![0,0,10000,0],![3644,4372,191,1793],![4372,3644,1793,191],
    ![5957,0,0,4043],![9319,0,681,0],![6613,683,0,2704],![9131,802,0,67]]

theorem weights6985_nonneg (i : Fin 8) (k : Fin 4) : 0≤weights6985 i k := by
  fin_cases i <;> fin_cases k <;> decide +kernel

def blend6985 (A B : Data) (i : Fin 8) (X Y Z R x : ℝ) : ℝ :=
  weights6985 i 0*A.row (6985/10000) X Y Z R x +
  weights6985 i 1*A.row (6985/10000) Y X (-Z) R (π/2-x) +
  weights6985 i 2*B.row (6985/10000) X Y Z R x +
  weights6985 i 3*B.row (6985/10000) Y X (-Z) R (π/2-x)

def vertex6985 (A B : Data) (i j : Fin 8) (R x : ℝ) : ℝ :=
  blend6985 A B i (vx6985 j/20000) (vy6985 j/20000) (vz6985 j/20000) R x

def Rows6985 (A B : Data) : Prop :=
  ∀ (i j : Fin 8) (R : ℝ), R=9/10 ∨ R=1 →
    ∀ x, 0<vertex6985 A B i j R x + vertex6985 A B j i R x

#print axioms vx6985
#print axioms vy6985
#print axioms vz6985
#print axioms weights6985
#print axioms weights6985_nonneg
#print axioms blend6985
#print axioms vertex6985
#print axioms Rows6985

end KuramotoCore.Round12.Hull
end
