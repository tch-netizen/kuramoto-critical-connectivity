import Hull700Vectors
import Hull6985Defs

namespace KuramotoCore.Round12.Hull
open Arc.Digits

/-- Test the linear form after clearing the seventh power of the positive
denominator. A unit of strict slack is removed from the constant term. -/
def testRay6985 (w : Fin 15 → ℤ) (k : Fin 4) (u v : E) : Bool :=
  E.check (2^224) 15 15 (edot (ray k u v).vec (fun i=>zi (w i))-1)

def testSpan6985 (w : Fin 15 → ℤ) (k : Fin 4) (j d : ℕ) : Bool :=
  testRay6985 w k (E.lit j + E.lit (j+1)*E.x) (E.lit d*(1+E.x))

/-- A half-open interval is accepted directly or via its two dyadic children. -/
def testDyadic6985 (w : Fin 15 → ℤ) (k : Fin 4) : ℕ → ℕ → ℕ → Bool
  | 0,j,d => testSpan6985 w k j d
  | n+1,j,d => testSpan6985 w k j d ||
      (testDyadic6985 w k n (2*j) (2*d) && testDyadic6985 w k n (2*j+1) (2*d))

def testCircle6985 (w : Fin 15 → ℤ) (k : Fin 4) : Bool :=
  testDyadic6985 w k 5 0 1 && testRay6985 w k 1 1

private theorem dyadic_cover6985 {w : Fin 15 → ℤ} {k : Fin 4} {n j d : ℕ}
    (h : testDyadic6985 w k n j d) (hd : 0<d) {r : ℝ} (ha : (j:ℝ)≤r*d) (hb : r*d<j+1) :
    ∃ (u v : E) (X : ℝ), 0≤X ∧ 0<E.val X 0 v ∧ E.val X 0 u=r*E.val X 0 v ∧ testRay6985 w k u v := by
  have direct (i m : ℕ) (hm : 0<m) (hl : (i:ℝ)≤r*m) (hr : r*m < i+1) (hh : testSpan6985 w k i m) :
      ∃ (u v : E) (X : ℝ), 0≤X ∧ 0<E.val X 0 v ∧ E.val X 0 u=r*E.val X 0 v ∧ testRay6985 w k u v := by
    let X := (r*m-i)/(i+1-r*m)
    have hx : 0≤X := div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hr).le
    refine ⟨_,_,X,hx,?_,?_,hh⟩
    · have : 0<(m:ℝ) := by exact_mod_cast hm
      norm_num
      positivity
    · have he : X*(i+1-r*m)=r*m-i := div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
      norm_num
      linarith only [he]
  induction n generalizing j d with
  | zero => exact direct j d hd ha hb h
  | succ n ih =>
    rw [testDyadic6985,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with hh|⟨hl,hr⟩
    · exact direct j d hd ha hb hh
    rcases lt_or_ge (r*(2*d)) (2*j+1) with hh|hh
    · apply ih hl (by omega) <;> push_cast <;> linarith only [ha,hh]
    · apply ih hr (by omega) <;> push_cast <;> linarith only [hb,hh]

theorem testCircle6985_sound {w : Fin 15 → ℤ} (h : ∀ k,testCircle6985 w k) (x : ℝ) :
    0 < poly w x := by
  obtain ⟨k,r,ha,hb,hc⟩ := chart x
  have hk := h k
  rw [testCircle6985,Bool.and_eq_true] at hk
  obtain ⟨hd,he⟩ := hk
  have hw : ∃ (u v : E) (X : ℝ), 0≤X ∧ 0<E.val X 0 v ∧ E.val X 0 u=r*E.val X 0 v ∧
      testRay6985 w k u v := by
    rcases hb.eq_or_lt with h₁|h₁
    · exact ⟨1,1,0,le_rfl,by norm_num,by norm_num [h₁],he⟩
    · exact dyadic_cover6985 hd (by decide) (by simpa using ha : ((0:ℕ):ℝ)≤r*↑(1:ℕ)) (by simpa using h₁)
  obtain ⟨u,v,X,hX,hv,hu,hw'⟩ := hw
  obtain ⟨L,hL,ht⟩ := hc u v X 0 hv hu
  unfold testRay6985 at hw'
  have hs := E.sound hw' hX le_rfl
  have hg : (fun i=>E.val X 0 ((ray k u v).vec i)) = L^7 • b7 x := funext (rep_vec ht)
  simp only [E.val_sub,val_edot,hg,val_zi,smul_dotProduct,smul_eq_mul,E.val_num,
    Nat.cast_one] at hs
  apply pos_of_mul_pos_right _ (pow_nonneg hL.le 7)
  change 0<L^7*dotProduct (b7 x) (fun i=>(w i:ℝ))
  linarith only [hs]

#print axioms testRay6985
#print axioms testSpan6985
#print axioms testDyadic6985
#print axioms testCircle6985
#print axioms testCircle6985_sound

end KuramotoCore.Round12.Hull


namespace KuramotoCore.Round12.Hull
open Real

def Price.rowVec6985 (p : Price) (X Y Z R : ℤ) (i : Fin 15) : ℤ :=
  27940*p.a i-40000*p.F i 0-2*X*p.F i 1-2*Y*p.F i 2-2*Z*p.F i 3-2*R*p.F i 4-
    (if i=0 then p.s*(20000-R) else 0)

theorem row_linear6985 (D : Data) (X Y Z R x : ℝ) :
    D.row (6985/10000) X Y Z R x =
      6985/10000*D.A x-(D.J x 0+D.J x 1*X+D.J x 2*Y+D.J x 3*Z+D.J x 4*R)-D.s*(1-R)/2 := by
  simp only [Data.row,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,mul_zero,mul_one,add_zero]
  ring!

theorem Price.poly_rowVec6985 (p : Price) (X Y Z R : ℤ) (x : ℝ) :
    poly (p.rowVec6985 X Y Z R) x =
      40000*p.data.row (6985/10000) (X/20000) (Y/20000) (Z/20000) (R/20000) x := by
  let J := fun j : Fin 6 => fun i : Fin 15 => (p.F i j:ℝ)
  have he : (fun i=>(p.rowVec6985 X Y Z R i:ℝ)) =
      (27940:ℝ) • (fun i=>(p.a i:ℝ)) - (40000:ℝ) • J 0 -
      (2*(X:ℝ)) • J 1 - (2*(Y:ℝ)) • J 2 - (2*(Z:ℝ)) • J 3 - (2*(R:ℝ)) • J 4 -
      Pi.single 0 ((p.s:ℝ)*(20000-R)) := by
    funext i
    by_cases hi : i=0 <;> simp [rowVec6985,J,hi,Pi.single_apply]
  rw [poly,he,row_linear6985]
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_single,
    show b7 x 0=1 by rfl,Price.data,J]
  ring

def vertexVec6985 (p q : Price) (i j : Fin 8) (R : ℤ) : Fin 15 → ℤ :=
  let X := vx6985 j
  let Y := vy6985 j
  let Z := vz6985 j
  weights6985 i 0 • p.rowVec6985 X Y Z R +
  weights6985 i 1 • reflectVec700 (p.rowVec6985 Y X (-Z) R) +
  weights6985 i 2 • q.rowVec6985 X Y Z R +
  weights6985 i 3 • reflectVec700 (q.rowVec6985 Y X (-Z) R)

theorem poly_vertexVec6985 (p q : Price) (i j : Fin 8) (R : ℤ) (x : ℝ) :
    poly (vertexVec6985 p q i j R) x =
      40000*vertex6985 p.data q.data i j (R/20000) x := by
  simp only [vertexVec6985,poly_add700,poly_smul700,poly_reflectVec700,
    Price.poly_rowVec6985,vertex6985,blend6985,Int.cast_neg,neg_div]
  ring

def testVertex6985 (p q : Price) (i j : Fin 8) (R : ℤ) (k : Fin 4) : Bool :=
  testCircle6985 (vertexVec6985 p q i j R+vertexVec6985 p q j i R) k

theorem testVertex6985_sound {p q : Price} {i j : Fin 8} {R : ℤ}
    (h : ∀ k,testVertex6985 p q i j R k) (x : ℝ) :
    0<vertex6985 p.data q.data i j (R/20000) x + vertex6985 p.data q.data j i (R/20000) x := by
  have hh := testCircle6985_sound h x
  rw [poly_add700,poly_vertexVec6985,poly_vertexVec6985] at hh
  linarith only [hh]

#print axioms Price.rowVec6985
#print axioms row_linear6985
#print axioms Price.poly_rowVec6985
#print axioms vertexVec6985
#print axioms poly_vertexVec6985
#print axioms testVertex6985
#print axioms testVertex6985_sound

end KuramotoCore.Round12.Hull
