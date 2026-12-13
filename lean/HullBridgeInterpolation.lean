import HullBridgeVectors

noncomputable section
namespace KuramotoCore.Round12.Hull.Bridge

variable {p : Plan} {X Y Z t R : ℝ} {w : Fin 8 → ℝ} {A B : Data}

def mix (p : Plan) (A B : Data) (t : ℝ) (i : Fin 8) (X Y Z R x : ℝ) : ℝ :=
  line t (blend p A B false i X Y Z R x) (blend p A B true i X Y Z R x)

def corner (p : Plan) (A B : Data) (t R : ℝ) (i j : Fin 8) (x : ℝ) : ℝ :=
  mix p A B t i (coord p.vx t j) (coord p.vy t j) (coord p.vz t j) R x

set_option maxHeartbeats 1800000 in
private theorem blend_corner (p : Plan) (A B : Data) (r : Bool) (t R : ℝ) (i j : Fin 8)
    (x : ℝ) (h : R=1-t/10) :
    blend p A B r i (coord p.vx t j) (coord p.vy t j) (coord p.vz t j) R x =
    line t (vertex p A B r false i j x) (vertex p A B r true i j x) := by
  rw [h]
  simp only [coord,line,vertex,blend,row_linear,vr,if_true,Bool.false_eq_true,if_false]
  push_cast
  ring

private theorem corner_pos (h : Rows p A B) (ht : 0<t) (ht' : t≤1)
    (hr : R=1-t/10) (i j : Fin 8) (x : ℝ) :
    0<corner p A B t R i j x+corner p A B t R j i x := by
  have eq : corner p A B t R i j x+corner p A B t R j i x =
      (1-t)^2*face p A B false false i j x +
      t*(1-t)*(face p A B false true i j x+face p A B true false i j x) +
      t^2*face p A B true true i j x := by
    simp only [corner,mix,blend_corner p A B _ t R _ _ x hr,face,line]
    ring
  rw [eq]
  obtain ⟨h₀,h₁,h₂⟩ := h i j x
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg (sq_nonneg _) h₀.le)
      (mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr ht')) h₂.le))
    (mul_pos (pow_pos ht 2) h₁)

set_option maxHeartbeats 3000000 in
private theorem blend_affine (p : Plan) (t : ℝ) (A B : Data) (i : Fin 8) (R x : ℝ) :
    ∃ a b c d : ℝ, ∀ U V T : ℝ, mix p A B t i U V T R x = a+U*b+V*c+T*d := by
  let f := fun U V T => mix p A B t i U V T R x
  refine ⟨f 0 0 0,f 1 0 0-f 0 0 0,f 0 1 0-f 0 0 0,f 0 0 1-f 0 0 0,?_⟩
  intros
  simp only [f,mix,line,blend,row_linear]
  ring

private theorem bary_sum (hw : Coords p t w X Y Z) (A B : Data) (i : Fin 8) (R x : ℝ) :
    (∑j,w j*corner p A B t R i j x) = mix p A B t i X Y Z R x := by
  obtain ⟨a,b,c,d,h⟩ := blend_affine p t A B i R x
  simp only [corner,h,mul_add,←mul_assoc,Finset.sum_add_distrib,
    ←Finset.sum_mul,hw.total,hw.first,hw.second,hw.third,one_mul]

private theorem bary_pos (hw : Coords p t w X Y Z) (f : Fin 8 → ℝ) (hf : ∀ i,0<f i) :
    0<∑i,w i*f i := by
  have hh : 0<∑i,w i := by rw [hw.total]; norm_num
  have hp' : ∃i,0<w i := by
    by_contra! hn
    exact (not_lt_of_ge (Finset.sum_nonpos (fun i _=>hn i))) hh
  obtain ⟨i,hp⟩ := hp'
  exact Finset.sum_pos' (fun j _=>mul_nonneg (hw.pos j) (hf j).le)
    ⟨i,Finset.mem_univ _,mul_pos hp (hf i)⟩

theorem Rows.positive (h : Rows p A B) (hw : Coords p t w X Y Z) (ht : 0<t) (ht' : t≤1) (hr : R=1-t/10)
    (x : ℝ) : 0<∑i,w i*mix p A B t i X Y Z R x := by
  have hh : 0<∑i,w i*(∑j,w j*(corner p A B t R i j x+corner p A B t R j i x)) :=
    bary_pos hw _ (fun i=>bary_pos hw _ (fun j=>corner_pos h ht ht' hr i j x))
  simp only [mul_add,Finset.sum_add_distrib,bary_sum hw] at hh
  have hs : (∑i,w i*(∑j,w j*corner p A B t R j i x)) =
      ∑i,w i*mix p A B t i X Y Z R x := by
    simp only [←bary_sum hw,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _=>Finset.sum_congr rfl (fun i _=>by ring))
  rw [hs] at hh
  linarith only [hh]

#print axioms mix
#print axioms corner
#print axioms Rows.positive

end KuramotoCore.Round12.Hull.Bridge
end
