import Hull700Weights
import Hull700Vectors

namespace KuramotoCore.Round12.Hull

variable {X Y Z R : ℝ} {w : Fin 8 → ℝ} {A B : Data}

set_option maxHeartbeats 1200000 in
private theorem blend_affine (A B : Data) (i : Fin 8) (R x : ℝ) :
    ∃ a b c d : ℝ, ∀ U V T : ℝ, blend700 A B i U V T R x = a+U*b+V*c+T*d := by
  let f := fun U V T => blend700 A B i U V T R x
  refine ⟨f 0 0 0,f 1 0 0-f 0 0 0,f 0 1 0-f 0 0 0,f 0 0 1-f 0 0 0,?_⟩
  intros
  simp only [f,blend700,row_linear700]
  ring

private theorem bary_sum (hw : Coords700 w X Y Z) (A B : Data) (i : Fin 8) (R x : ℝ) :
    (∑j,w j*vertex700 A B i j R x) = blend700 A B i X Y Z R x := by
  obtain ⟨a,b,c,d,h⟩ := blend_affine A B i R x
  simp only [vertex700,h,mul_add,←mul_assoc,Finset.sum_add_distrib,
    ←Finset.sum_mul,hw.total,hw.first,hw.second,hw.third,one_mul]

private theorem bary_pos (hw : Coords700 w X Y Z) (f : Fin 8 → ℝ) (hf : ∀ i,0<f i) :
    0<∑i,w i*f i := by
  have hh : 0<∑i,w i := by rw [hw.total]; norm_num
  have hp' : ∃i,0<w i := by
    by_contra! hn
    exact (not_lt_of_ge (Finset.sum_nonpos (fun i _=>hn i))) hh
  obtain ⟨i,hp⟩ := hp'
  exact Finset.sum_pos' (fun j _=>mul_nonneg (hw.pos j) (hf j).le)
    ⟨i,Finset.mem_univ _,mul_pos hp (hf i)⟩

private theorem face_pos (h : Rows700 A B) (hw : Coords700 w X Y Z) (hr : R=9/10 ∨ R=1)
    (x : ℝ) : 0<∑i,w i*blend700 A B i X Y Z R x := by
  have hh : 0<∑i,w i*(∑j,w j*(vertex700 A B i j R x+vertex700 A B j i R x)) :=
    bary_pos hw _ (fun i=>bary_pos hw _ (fun j=>h i j R hr x))
  simp only [mul_add,Finset.sum_add_distrib,bary_sum hw] at hh
  have hs : (∑i,w i*(∑j,w j*vertex700 A B j i R x)) =
      ∑i,w i*blend700 A B i X Y Z R x := by
    simp only [←bary_sum hw,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _=>Finset.sum_congr rfl (fun i _=>by ring))
  rw [hs] at hh
  linarith only [hh]

set_option maxHeartbeats 1200000 in
private theorem blend_segment (A B : Data) (i : Fin 8) (X Y Z R x : ℝ) :
    blend700 A B i X Y Z R x =
    (10-10*R)*blend700 A B i X Y Z (9/10) x+(10*R-9)*blend700 A B i X Y Z 1 x := by
  simp only [blend700,row_linear700]
  ring

/-- Every mixed coefficient is positive at the two extreme fourth moments.
Summing these coefficients in the physical barycentric weights counts the
actual row twice. Then interpolate the fourth moment on its own segment. -/
theorem Rows700.positive (h : Rows700 A B) (hw : Coords700 w X Y Z)
    (hr : 9/10≤R) (hr' : R<1) (x : ℝ) :
    0<∑i,w i*blend700 A B i X Y Z R x := by
  have hlo := face_pos (R:=9/10) h hw (.inl rfl) x
  have hhi := face_pos (R:=1) h hw (.inr rfl) x
  have he : (∑i,w i*blend700 A B i X Y Z R x) =
      (10-10*R)*(∑i,w i*blend700 A B i X Y Z (9/10) x)+
      (10*R-9)*(∑i,w i*blend700 A B i X Y Z 1 x) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [blend_segment A B i X Y Z R]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith only [hr']) hlo)
    (mul_nonneg (by linarith only [hr]) hhi.le)

#print axioms Rows700.positive

end KuramotoCore.Round12.Hull
