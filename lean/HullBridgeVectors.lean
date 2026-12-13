import Hull6985Vectors
import HullBridgeDefs

namespace KuramotoCore.Round12.Hull.Bridge
open Real

def rowVec (p : Plan) (q : Price) (X Y Z R : ℤ) (i : Fin 15) : ℤ :=
  4*p.density*q.a i-4000000*q.F i 0-2*X*q.F i 1-2*Y*q.F i 2-2*Z*q.F i 3-2*R*q.F i 4-
    (if i=0 then q.s*(2000000-R) else 0)

theorem row_linear (D : Data) (μ X Y Z R x : ℝ) :
    D.row μ X Y Z R x =
      μ*D.A x-(D.J x 0+D.J x 1*X+D.J x 2*Y+D.J x 3*Z+D.J x 4*R)-D.s*(1-R)/2 := by
  simp only [Data.row,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,mul_zero,mul_one,add_zero]
  ring!

theorem poly_rowVec (p : Plan) (q : Price) (X Y Z R : ℤ) (x : ℝ) :
    poly (rowVec p q X Y Z R) x =
      4000000*q.data.row p.μ (X/2000000) (Y/2000000) (Z/2000000) (R/2000000) x := by
  let J := fun j : Fin 6 => fun i : Fin 15 => (q.F i j:ℝ)
  have he : (fun i=>(rowVec p q X Y Z R i:ℝ)) =
      (4*(p.density:ℝ)) • (fun i=>(q.a i:ℝ)) - (4000000:ℝ) • J 0 -
      (2*(X:ℝ)) • J 1 - (2*(Y:ℝ)) • J 2 - (2*(Z:ℝ)) • J 3 - (2*(R:ℝ)) • J 4 -
      Pi.single 0 ((q.s:ℝ)*(2000000-R)) := by
    funext i
    by_cases hi : i=0 <;> simp [rowVec,J,hi,Pi.single_apply]
  rw [poly,he,row_linear]
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_single,
    show b7 x 0=1 by rfl,Price.data,J,Plan.μ]
  ring

def vertexVec (p : Plan) (a b : Price) (r s : Bool) (i j : Fin 8) : Fin 15 → ℤ :=
  let X := p.vx s j
  let Y := p.vy s j
  let Z := p.vz s j
  let R := vr s
  p.weight r i 0 • rowVec p a X Y Z R +
  p.weight r i 1 • reflectVec700 (rowVec p a Y X (-Z) R) +
  p.weight r i 2 • rowVec p b X Y Z R +
  p.weight r i 3 • reflectVec700 (rowVec p b Y X (-Z) R)

theorem poly_vertexVec (p : Plan) (a b : Price) (r s : Bool) (i j : Fin 8) (x : ℝ) :
    poly (vertexVec p a b r s i j) x = 4000000*vertex p a.data b.data r s i j x := by
  simp only [vertexVec,poly_add700,poly_smul700,poly_reflectVec700,
    poly_rowVec,vertex,blend,Int.cast_neg,neg_div]
  ring

def faceVec (p : Plan) (a b : Price) (r s : Bool) (i j : Fin 8) : Fin 15 → ℤ :=
  vertexVec p a b r s i j + vertexVec p a b r s j i

theorem poly_faceVec (p : Plan) (a b : Price) (r s : Bool) (i j : Fin 8) (x : ℝ) :
    poly (faceVec p a b r s i j) x = 4000000*face p a.data b.data r s i j x := by
  rw [faceVec,poly_add700,poly_vertexVec,poly_vertexVec,face,mul_add]

def verify (p : Plan) (a b : Price) (r : Fin 3) (i j : Fin 8) (k : Fin 4) : Bool :=
  let f := faceVec p a b
  testCircle6985 (if r=0 then f false false i j else if r=1 then f true true i j
    else f false true i j + f true false i j) k

def plane (p : Plan) (a b : Price) (r : Fin 3) (i : Fin 8) : Bool :=
  (List.finRange 8).all fun j =>
    if i≤j then (List.finRange 4).all (verify p a b r i j) else true

theorem rows_of_plane {p : Plan} {a b : Price} (h : ∀ r i,plane p a b r i) :
    Rows p a.data b.data := by
  intro i j x
  have hs (i j : Fin 8) (hij : i≤j) (r : Fin 3) : ∀ k, verify p a b r i j k := by
    have hh := h r i
    simp only [plane,List.all_eq_true] at hh
    have hx := hh j (by simp)
    rw [if_pos hij,List.all_eq_true] at hx
    intro k
    exact hx k (by simp)
  have hv (i j : Fin 8) (hij : i≤j) :
      0<face p a.data b.data false false i j x ∧
      0<face p a.data b.data true true i j x ∧
      0<face p a.data b.data false true i j x + face p a.data b.data true false i j x := by
    have hh := hs i j hij
    simp only [verify] at hh
    have a₀ := testCircle6985_sound (hh 0) x
    have a₁ := testCircle6985_sound (hh 1) x
    have a₂ := testCircle6985_sound (hh 2) x
    change 0 < poly (faceVec p a b false true i j + faceVec p a b true false i j) x at a₂
    norm_num [poly_faceVec,poly_add700] at a₀ a₁ a₂
    exact ⟨by linarith only [a₀],by linarith only [a₁],by linarith only [a₂]⟩
  rcases le_total i j with hij|hji
  · exact hv i j hij
  · have hc (u v : Bool) : face p a.data b.data u v i j x = face p a.data b.data u v j i x :=
      add_comm _ _
    simp only [hc]
    exact hv j i hji

#print axioms rowVec
#print axioms row_linear
#print axioms poly_rowVec
#print axioms vertexVec
#print axioms poly_vertexVec
#print axioms faceVec
#print axioms poly_faceVec
#print axioms verify
#print axioms plane
#print axioms rows_of_plane

end KuramotoCore.Round12.Hull.Bridge
