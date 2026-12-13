import HullDefs

noncomputable section
namespace KuramotoCore.Round12.Hull
open Real

/-- Vertices in ten-thousandths. Each adjacent low/high pair lies over the
same point in the XY plane. -/
def vx700 : Fin 8 → ℤ := ![0,0,235,235,416,416,416,416]
def vy700 : Fin 8 → ℤ := ![0,0,235,235,0,0,54,54]
def vz700 : Fin 8 → ℤ := ![-2200,2200,-320,320,-952,120,-682,-42]

/-- Weights on A, its reflection, B, and its reflection, respectively.
The common factor of 100 is left in the row. -/
def weights700 : Fin 8 → Fin 4 → ℤ :=
  ![![0,0,0,100],![0,0,100,0],![42,43,0,15],![42,43,15,0],
    ![57,0,0,43],![95,0,5,0],![69,0,0,31],![92,6,0,2]]

theorem weights700_nonneg (i : Fin 8) (k : Fin 4) : 0≤weights700 i k := by
  fin_cases i <;> fin_cases k <;> decide +kernel

def blend700 (A B : Data) (i : Fin 8) (X Y Z R x : ℝ) : ℝ :=
  weights700 i 0*A.row (700/1000) X Y Z R x +
  weights700 i 1*A.row (700/1000) Y X (-Z) R (π/2-x) +
  weights700 i 2*B.row (700/1000) X Y Z R x +
  weights700 i 3*B.row (700/1000) Y X (-Z) R (π/2-x)

def vertex700 (A B : Data) (i j : Fin 8) (R x : ℝ) : ℝ :=
  blend700 A B i (vx700 j/10000) (vy700 j/10000) (vz700 j/10000) R x

def Rows700 (A B : Data) : Prop :=
  ∀ (i j : Fin 8) (R : ℝ), R=9/10 ∨ R=1 →
    ∀ x, 0<vertex700 A B i j R x + vertex700 A B j i R x

#print axioms vx700
#print axioms vy700
#print axioms vz700
#print axioms weights700
#print axioms weights700_nonneg
#print axioms blend700
#print axioms vertex700
#print axioms Rows700

end KuramotoCore.Round12.Hull
end
