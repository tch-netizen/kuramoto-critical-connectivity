import HullRowCheck
import Hull700Defs

namespace KuramotoCore.Round12.Hull
open Real

def reflectVec700 (w : Fin 15 → ℤ) : Fin 15 → ℤ :=
  ![w 0,w 2,w 1,-w 3,w 4,-w 6,-w 5,w 7,-w 8,w 10,w 9,-w 11,w 12,-w 14,-w 13]

set_option maxHeartbeats 1200000 in
theorem poly_reflectVec700 (w : Fin 15 → ℤ) (x : ℝ) :
    poly (reflectVec700 w) x = poly w (π/2-x) := by
  have hc1 : cos (1*(π/2-x))=sin (1*x) := by
    rw [show (1:ℝ)*(π/2-x)=(1:ℝ)*(π/2)-1*x+(0:ℤ)*(2*π) by push_cast; ring,cos_add_int_mul_two_pi]
    norm_num [cos_sub,show (2:ℝ)*(π/2)=π by ring,show (3:ℝ)*(π/2)=π+π/2 by ring,sin_add,cos_add]
  have hs1 : sin (1*(π/2-x))=cos (1*x) := by
    rw [show (1:ℝ)*(π/2-x)=(1:ℝ)*(π/2)-1*x+(0:ℤ)*(2*π) by push_cast; ring,sin_add_int_mul_two_pi]
    norm_num [sin_sub,show (2:ℝ)*(π/2)=π by ring,show (3:ℝ)*(π/2)=π+π/2 by ring,sin_add,cos_add]
  have hc2 : cos (2*(π/2-x))=-cos (2*x) := by
    rw [show (2:ℝ)*(π/2-x)=(2:ℝ)*(π/2)-2*x+(0:ℤ)*(2*π) by push_cast; ring,cos_add_int_mul_two_pi]
    norm_num [cos_sub,show (2:ℝ)*(π/2)=π by ring,show (3:ℝ)*(π/2)=π+π/2 by ring,sin_add,cos_add]
  have hs2 : sin (2*(π/2-x))=sin (2*x) := by
    rw [show (2:ℝ)*(π/2-x)=(2:ℝ)*(π/2)-2*x+(0:ℤ)*(2*π) by push_cast; ring,sin_add_int_mul_two_pi]
    norm_num [sin_sub,show (2:ℝ)*(π/2)=π by ring,show (3:ℝ)*(π/2)=π+π/2 by ring,sin_add,cos_add]
  have hc3 : cos (3*(π/2-x))=-sin (3*x) := by
    rw [show (3:ℝ)*(π/2-x)=(3:ℝ)*(π/2)-3*x+(0:ℤ)*(2*π) by push_cast; ring,cos_add_int_mul_two_pi]
    norm_num [cos_sub,show (2:ℝ)*(π/2)=π by ring,show (3:ℝ)*(π/2)=π+π/2 by ring,sin_add,cos_add]
  have hs3 : sin (3*(π/2-x))=-cos (3*x) := by
    rw [show (3:ℝ)*(π/2-x)=(3:ℝ)*(π/2)-3*x+(0:ℤ)*(2*π) by push_cast; ring,sin_add_int_mul_two_pi]
    norm_num [sin_sub,show (2:ℝ)*(π/2)=π by ring,show (3:ℝ)*(π/2)=π+π/2 by ring,sin_add,cos_add]
  have hc4 : cos (4*(π/2-x))=cos (4*x) := by
    rw [show (4:ℝ)*(π/2-x)=(0:ℝ)*(π/2)-4*x+(1:ℤ)*(2*π) by push_cast; ring,cos_add_int_mul_two_pi]
    norm_num [cos_sub,show (2:ℝ)*(π/2)=π by ring,show (3:ℝ)*(π/2)=π+π/2 by ring,sin_add,cos_add]
  have hs4 : sin (4*(π/2-x))=-sin (4*x) := by
    rw [show (4:ℝ)*(π/2-x)=(0:ℝ)*(π/2)-4*x+(1:ℤ)*(2*π) by push_cast; ring,sin_add_int_mul_two_pi]
    norm_num [sin_sub,show (2:ℝ)*(π/2)=π by ring,show (3:ℝ)*(π/2)=π+π/2 by ring,sin_add,cos_add]
  have hc5 : cos (5*(π/2-x))=sin (5*x) := by
    rw [show (5:ℝ)*(π/2-x)=(1:ℝ)*(π/2)-5*x+(1:ℤ)*(2*π) by push_cast; ring,cos_add_int_mul_two_pi]
    norm_num [cos_sub,show (2:ℝ)*(π/2)=π by ring,show (3:ℝ)*(π/2)=π+π/2 by ring,sin_add,cos_add]
  have hs5 : sin (5*(π/2-x))=cos (5*x) := by
    rw [show (5:ℝ)*(π/2-x)=(1:ℝ)*(π/2)-5*x+(1:ℤ)*(2*π) by push_cast; ring,sin_add_int_mul_two_pi]
    norm_num [sin_sub,show (2:ℝ)*(π/2)=π by ring,show (3:ℝ)*(π/2)=π+π/2 by ring,sin_add,cos_add]
  have hc6 : cos (6*(π/2-x))=-cos (6*x) := by
    rw [show (6:ℝ)*(π/2-x)=(2:ℝ)*(π/2)-6*x+(1:ℤ)*(2*π) by push_cast; ring,cos_add_int_mul_two_pi]
    norm_num [cos_sub,show (2:ℝ)*(π/2)=π by ring,show (3:ℝ)*(π/2)=π+π/2 by ring,sin_add,cos_add]
  have hs6 : sin (6*(π/2-x))=sin (6*x) := by
    rw [show (6:ℝ)*(π/2-x)=(2:ℝ)*(π/2)-6*x+(1:ℤ)*(2*π) by push_cast; ring,sin_add_int_mul_two_pi]
    norm_num [sin_sub,show (2:ℝ)*(π/2)=π by ring,show (3:ℝ)*(π/2)=π+π/2 by ring,sin_add,cos_add]
  have hc7 : cos (7*(π/2-x))=-sin (7*x) := by
    rw [show (7:ℝ)*(π/2-x)=(3:ℝ)*(π/2)-7*x+(1:ℤ)*(2*π) by push_cast; ring,cos_add_int_mul_two_pi]
    norm_num [cos_sub,show (2:ℝ)*(π/2)=π by ring,show (3:ℝ)*(π/2)=π+π/2 by ring,sin_add,cos_add]
  have hs7 : sin (7*(π/2-x))=-cos (7*x) := by
    rw [show (7:ℝ)*(π/2-x)=(3:ℝ)*(π/2)-7*x+(1:ℤ)*(2*π) by push_cast; ring,sin_add_int_mul_two_pi]
    norm_num [sin_sub,show (2:ℝ)*(π/2)=π by ring,show (3:ℝ)*(π/2)=π+π/2 by ring,sin_add,cos_add]
  simp only [one_mul] at hc1 hs1
  simp only [poly,dotProduct,b7,reflectVec700,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Int.cast_neg,
    hc1,hs1,hc2,hs2,hc3,hs3,hc4,hs4,hc5,hs5,hc6,hs6,hc7,hs7]
  ring!

def Price.rowVec700 (p : Price) (X Y Z R : ℤ) (i : Fin 15) : ℤ :=
  14000*p.a i-20000*p.F i 0-2*X*p.F i 1-2*Y*p.F i 2-2*Z*p.F i 3-2*R*p.F i 4-
    (if i=0 then p.s*(10000-R) else 0)

theorem row_linear700 (D : Data) (X Y Z R x : ℝ) :
    D.row (700/1000) X Y Z R x =
      700/1000*D.A x-(D.J x 0+D.J x 1*X+D.J x 2*Y+D.J x 3*Z+D.J x 4*R)-D.s*(1-R)/2 := by
  simp only [Data.row,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,mul_zero,mul_one,add_zero]
  ring!

theorem Price.poly_rowVec700 (p : Price) (X Y Z R : ℤ) (x : ℝ) :
    poly (p.rowVec700 X Y Z R) x =
      20000*p.data.row (700/1000) (X/10000) (Y/10000) (Z/10000) (R/10000) x := by
  let J := fun j : Fin 6 => fun i : Fin 15 => (p.F i j:ℝ)
  have he : (fun i=>(p.rowVec700 X Y Z R i:ℝ)) =
      (14000:ℝ) • (fun i=>(p.a i:ℝ)) - (20000:ℝ) • J 0 -
      (2*(X:ℝ)) • J 1 - (2*(Y:ℝ)) • J 2 - (2*(Z:ℝ)) • J 3 - (2*(R:ℝ)) • J 4 -
      Pi.single 0 ((p.s:ℝ)*(10000-R)) := by
    funext i
    by_cases hi : i=0 <;> simp [rowVec700,J,hi,Pi.single_apply]
  rw [poly,he,row_linear700]
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_single,
    show b7 x 0=1 by rfl,Price.data,J]
  ring

theorem poly_add700 (a b : Fin 15 → ℤ) (x : ℝ) :
    poly (a+b) x = poly a x + poly b x := by
  have he : (fun i=>((a+b) i:ℝ)) = (fun i=>(a i:ℝ)) + (fun i=>(b i:ℝ)) := by
    funext i
    simp
  simp only [poly,he,dotProduct_add]

theorem poly_smul700 (c : ℤ) (w : Fin 15 → ℤ) (x : ℝ) :
    poly (c • w) x = c*poly w x := by
  have he : (fun i=>((c • w) i:ℝ)) = (c:ℝ) • (fun i=>(w i:ℝ)) := by
    funext i
    simp [smul_eq_mul]
  simp only [poly,he,dotProduct_smul,smul_eq_mul]

def vertexVec700 (p q : Price) (i j : Fin 8) (R : ℤ) : Fin 15 → ℤ :=
  let X := vx700 j
  let Y := vy700 j
  let Z := vz700 j
  weights700 i 0 • p.rowVec700 X Y Z R +
  weights700 i 1 • reflectVec700 (p.rowVec700 Y X (-Z) R) +
  weights700 i 2 • q.rowVec700 X Y Z R +
  weights700 i 3 • reflectVec700 (q.rowVec700 Y X (-Z) R)

theorem poly_vertexVec700 (p q : Price) (i j : Fin 8) (R : ℤ) (x : ℝ) :
    poly (vertexVec700 p q i j R) x =
      20000*vertex700 p.data q.data i j (R/10000) x := by
  simp only [vertexVec700,poly_add700,poly_smul700,poly_reflectVec700,
    Price.poly_rowVec700,vertex700,blend700,Int.cast_neg,neg_div]
  ring

def testVertex700 (p q : Price) (i j : Fin 8) (R : ℤ) (k : Fin 4) : Bool :=
  testCircle (vertexVec700 p q i j R+vertexVec700 p q j i R) k

theorem testVertex700_sound {p q : Price} {i j : Fin 8} {R : ℤ}
    (h : ∀ k,testVertex700 p q i j R k) (x : ℝ) :
    0<vertex700 p.data q.data i j (R/10000) x + vertex700 p.data q.data j i (R/10000) x := by
  have hh := testCircle_sound h x
  rw [poly_add700,poly_vertexVec700,poly_vertexVec700] at hh
  linarith only [hh]

#print axioms reflectVec700
#print axioms poly_reflectVec700
#print axioms Price.rowVec700
#print axioms row_linear700
#print axioms Price.poly_rowVec700
#print axioms poly_add700
#print axioms poly_smul700
#print axioms vertexVec700
#print axioms poly_vertexVec700
#print axioms testVertex700
#print axioms testVertex700_sound

end KuramotoCore.Round12.Hull
