import CurrentPolytope

noncomputable section
namespace KuramotoCore.Round12.Current
open Real Hull

set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

def AtPoint (x y z L : ℤ) :=
  ∀(k : Fin 4) (s e : Bool),lineCheck (row hard k (pick 6929 6930 e) L x y z) (k,s)=true

theorem vertex0 : AtPoint 0 0 0 900 := by
  intro k s
  fin_cases k <;> cases s <;> decide +kernel

theorem vertex1 : AtPoint 778 0 778 1110 := by
  intro k s
  fin_cases k <;> cases s <;> decide +kernel

theorem vertex2 : AtPoint 473 473 0 900 := by
  intro k s
  fin_cases k <;> cases s <;> decide +kernel

theorem vertex3 : AtPoint 946 0 (-946) 1212 := by
  intro k s
  fin_cases k <;> cases s <;> decide +kernel

theorem vertex4 : AtPoint 0 946 946 1212 := by
  intro k s
  fin_cases k <;> cases s <;> decide +kernel

theorem vertex5 : AtPoint 0 0 2800 1068 := by
  intro k s
  fin_cases k <;> cases s <;> decide +kernel

theorem vertex6 : AtPoint 778 0 2800 1231 := by
  intro k s
  fin_cases k <;> cases s <;> decide +kernel

theorem vertex7 : AtPoint 0 946 2800 1323 := by
  intro k s
  fin_cases k <;> cases s <;> decide +kernel

structure Affine where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Affine.atXYZ (f : Affine) (x y z : ℝ) := f.a*x+f.b*y+f.c*z+f.d

def Affine.Pass (f : Affine) (x y z L : ℤ) :=
  f.atXYZ ((x:ℝ)/10000) ((y:ℝ)/10000) ((z:ℝ)/10000) ≤ (L:ℝ)/10000

def Affine.Tested (f : Affine) :=
  f.Pass 0 0 0 900 ∧
  f.Pass 778 0 778 1110 ∧
  f.Pass 473 473 0 900 ∧
  f.Pass 946 0 (-946) 1212 ∧
  f.Pass 0 946 946 1212 ∧
  f.Pass 0 0 2800 1068 ∧
  f.Pass 778 0 2800 1231 ∧
  f.Pass 0 946 2800 1323

def asAffine (k : Fin 4) (u μ : ℝ) : Affine :=
  let v := hard.q k u
  let N := 8*(hard.S:ℝ)
  ⟨2*(v 0-v 2)/N,2*(v 1-v 3)/N,(v 0-v 1+v 2-v 3)/N,
    ((-4*eval (hard.A k) u)*μ+(v 0+v 1+v 2+v 3))/N⟩

theorem asAffine_iff (k : Fin 4) (u μ x y z L : ℝ) :
    (asAffine k u μ).atXYZ x y z≤L ↔ rowOk hard k u μ L x y z := by
  have hp : (0:ℝ)<8*hard.S := by
    have hh : 0<hard.S := by decide +kernel
    positivity
  rw [row_linear]
  unfold linearRow Affine.atXYZ asAffine
  dsimp only
  simp only [div_mul_eq_mul_div,←add_div,div_le_iff₀ hp]
  constructor <;> intro hh <;> linarith only [hh]

theorem pass_of_vertex {k : Fin 4} {u μ : ℝ} (hu : Sector k u)
    (hm : 6929/10000≤μ) (hm' : μ≤6930/10000)
    {x y z L : ℤ} (h : AtPoint x y z L) : (asAffine k u μ).Pass x y z L := by
  obtain ⟨e,he⟩ := select (l:=6929) (h:=6930) (x:=μ)
    (by push_cast; exact hm) (by push_cast; exact hm') (-4*eval (hard.A k) u)
  have hh := row_bound hard k u hu (pick 6929 6930 e) L x y z (fun s=>h k s e)
  unfold Affine.Pass
  rw [asAffine_iff]
  rw [row_linear] at hh ⊢
  unfold linearRow at hh ⊢
  linarith only [he,hh]

theorem tested {k : Fin 4} {u μ : ℝ} (hu : Sector k u)
    (hm : 6929/10000≤μ) (hm' : μ≤6930/10000) : (asAffine k u μ).Tested :=
  ⟨pass_of_vertex hu hm hm' vertex0,
    pass_of_vertex hu hm hm' vertex1,
    pass_of_vertex hu hm hm' vertex2,
    pass_of_vertex hu hm hm' vertex3,
    pass_of_vertex hu hm hm' vertex4,
    pass_of_vertex hu hm hm' vertex5,
    pass_of_vertex hu hm hm' vertex6,
    pass_of_vertex hu hm hm' vertex7⟩

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.tested
