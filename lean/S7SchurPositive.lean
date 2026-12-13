import S7CornerStability

namespace KuramotoCore.S7Corner

def schurForm (F E B x y z : ℝ) : ℝ :=
  F*x^2+2*E*x*y+F*y^2+2*(F+E)*y*z+B*z^2

theorem schur_sos (F E B x y z : ℝ) (hF : F≠0) (hM : F-E≠0) :
    schurForm F E B x y z=
      F*(x+E/F*y)^2+((F+E)*(F-E)/F)*(y+F/(F-E)*z)^2+
        ((B*(F-E)-F*(F+E))/(F-E))*z^2 := by
  unfold schurForm
  field_simp
  ring

theorem schur_positive {F E B x y z : ℝ}
    (hP : 0<F+E) (hM : 0<F-E) (hB : 0<B*(F-E)-F*(F+E))
    (hn : x≠0 ∨ y≠0 ∨ z≠0) : 0<schurForm F E B x y z := by
  have hF : 0<F := by linarith
  have hd : 0<(F+E)*(F-E)/F := div_pos (mul_pos hP hM) hF
  have hc : 0<(B*(F-E)-F*(F+E))/(F-E) := div_pos hB hM
  rw [schur_sos F E B x y z hF.ne' hM.ne']
  have h1 := mul_nonneg hF.le (sq_nonneg (x+E/F*y))
  have h2 := mul_nonneg hd.le (sq_nonneg (y+F/(F-E)*z))
  have h3 := mul_nonneg hc.le (sq_nonneg z)
  by_cases hz : z=0
  · subst z
    by_cases hy : y=0
    · subst y
      have hx : x≠0 := by simpa using hn
      simpa using mul_pos hF (sq_pos_of_ne_zero hx)
    · have hp := mul_pos hd (sq_pos_of_ne_zero hy)
      simp only [mul_zero,add_zero,zero_pow (by decide : 2≠0)] at h1 h2 h3 ⊢
      linarith
  · have hp := mul_pos hc (sq_pos_of_ne_zero hz)
    linarith

noncomputable def reduced (q w A B C : ℝ) : ℝ :=
  u13 q w*((A-B)^2+(B-C)^2)+(2*(2+w^2)-u13 q w)*(C^2+A^2)-
    (((w-1)-q*(1+w))*(A-B)+(1+q)*A)^2-
    ((1-w)-q*(1+w))^2*(A-C)^2-
    (((w-1)-q*(1+w))*(B-C)-(1+q)*C)^2

theorem reduced_basis (q w x y z : ℝ) :
    reduced q w (y+2*z) (y-x+z) (-x+z)=schurForm (f q w) (e q w) (b33 q w) x y z := by
  unfold reduced schurForm u13 f e b33
  ring

theorem reduced_positive {q w A B C : ℝ}
    (hP : 0<f q w+e q w) (hM : 0<f q w-e q w)
    (hB : 0<b33 q w*(f q w-e q w)-f q w*(f q w+e q w))
    (hn : A≠0 ∨ B≠0 ∨ C≠0) : 0<reduced q w A B C := by
  let x := (A-B-C)/2
  let y := B-C
  let z := (A-B+C)/2
  have hA : y+2*z=A := by dsimp [y,z]; ring
  have hBB : y-x+z=B := by dsimp [x,y,z]; ring
  have hC : -x+z=C := by dsimp [x,z]; ring
  have hid := reduced_basis q w x y z
  rw [hA,hBB,hC] at hid
  rw [hid]
  apply schur_positive hP hM hB
  by_contra h
  push_neg at h
  rcases hn with ha | hb | hc
  · exact ha (by rw [h.2.1,h.2.2] at hA; linarith)
  · exact hb (by rw [h.1,h.2.1,h.2.2] at hBB; linarith)
  · exact hc (by rw [h.1,h.2.2] at hC; linarith)

theorem reduced_positive_below_corner {q w t A B C : ℝ}
    (hql : 13/20≤q) (hqu : q≤3253/5000) (hwl : 139/100≤w) (hwu : w≤7/5)
    (ht : 0<t) (htu : t≤1/100) (hf : f q w=0) (he : e q w=0)
    (hn : A≠0 ∨ B≠0 ∨ C≠0) : 0<reduced (q-t) w A B C := by
  obtain ⟨hP,hM,hB⟩ := leading_minors_positive hql hqu hwl hwu ht htu hf he
  exact reduced_positive hP hM hB hn

end KuramotoCore.S7Corner

#print axioms KuramotoCore.S7Corner.reduced_positive_below_corner
