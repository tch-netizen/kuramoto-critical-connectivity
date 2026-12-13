import KuramotoCore

namespace KuramotoCore.IdealStar

private theorem unit_square_poly_neg (u v : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hu1 : u < 1) (hv1 : v < 1)
    (ht : u + v < 3 / 2) :
    u^2*v^2 + 2*u^3 + 2*v^3 - 2*u^2 - 2*v^2 < 0 := by
  have huv : 0 < u*v := mul_pos hu hv
  have huv1 : u*v < 1 := by nlinarith [mul_pos hu (sub_pos.mpr hv1)]
  by_cases ht1 : u+v ≤ 1
  · have ha : (2*(u+v)-2)*(u^2+v^2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hb : u*v*(u*v-2*(u+v)) < 0 :=
      mul_neg_of_pos_of_neg huv (by nlinarith [mul_pos hu (sub_pos.mpr hv1)])
    rw [show u^2*v^2 + 2*u^3 + 2*v^3 - 2*u^2 - 2*v^2 =
      (2*(u+v)-2)*(u^2+v^2)+u*v*(u*v-2*(u+v)) by ring]
    linarith only [ha, hb]
  · have ha : (u+v-1)^2*(2*(u+v)-3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    have hb : (1-u)*(1-v)*(u*v-5*(u+v)+3) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
    rw [show u^2*v^2 + 2*u^3 + 2*v^3 - 2*u^2 - 2*v^2 =
      (u+v-1)^2*(2*(u+v)-3)+(1-u)*(1-v)*(u*v-5*(u+v)+3) by ring]
    linarith only [ha, hb]

private theorem rectangle_negative (p q A B M N : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hAM : A ≤ M) (hBN : B ≤ N)
    (hMp : M ≤ p^2) (hNq : N ≤ q^2)
    (hc : (M+N)^2-p^2*M-q^2*N < 0) :
    (A+B)^2-p^2*A-q^2*B < 0 := by
  have hM : 0 < M := lt_of_lt_of_le hA hAM
  have hN : 0 < N := lt_of_lt_of_le hB hBN
  have h1 : A*B*((M+N)^2-p^2*M-q^2*N) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hA hB) hc
  have h2 : A*(N-B)*(M^2-p^2*M) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact mul_nonneg hA.le (sub_nonneg.mpr hBN)
    · nlinarith [mul_nonneg hM.le (sub_nonneg.mpr hMp)]
  have h3 : (M-A)*B*(N^2-q^2*N) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact mul_nonneg (sub_nonneg.mpr hAM) hB.le
    · nlinarith [mul_nonneg hN.le (sub_nonneg.mpr hNq)]
  have hid : A*B*((M+N)^2-p^2*M-q^2*N) +
      A*(N-B)*(M^2-p^2*M) + (M-A)*B*(N^2-q^2*N) =
      M*N*(A*(M-p^2)+B*(N-q^2)+2*A*B) := by ring
  have hm : M*N*(A*(M-p^2)+B*(N-q^2)+2*A*B) < 0 := by
    linarith only [h1, h2, h3, hid]
  have hf : A*(M-p^2)+B*(N-q^2)+2*A*B < 0 :=
    (mul_lt_mul_left (mul_pos hM hN)).mp (by simpa using hm)
  have he1 := mul_nonneg hA.le (sub_nonneg.mpr hAM)
  have he2 := mul_nonneg hB.le (sub_nonneg.mpr hBN)
  nlinarith only [hf, he1, he2]

private theorem ordered_degree_le (p q a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hap : a ≤ p) (hbq : b ≤ q)
    (hpa : p+a ≤ 1/2) (hqb : q+b ≤ 1/2) (hpq : p ≤ q)
    (hpsd : p^2*a^2+q^2*b^2 ≤ (a^2+b^2)^2) : p+q ≤ 5/8 := by
  by_contra h
  have hd : 5/8 < p+q := lt_of_not_ge h
  have hp : 0 < p := lt_of_lt_of_le ha hap
  have hq : 0 < q := lt_of_lt_of_le hb hbq
  have hp2 : p < 1/2 := by linarith
  have hq2 : q < 1/2 := by linarith
  have hq4 : 1/4 < q := by linarith
  have haP : a^2 ≤ p^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hap) (add_pos hp ha).le]
  have hbN : b^2 ≤ (1/2-q)^2 := by nlinarith only [hqb, hb, hq2]
  have hNq : (1/2-q)^2 ≤ q^2 := by nlinarith only [hq4]
  by_cases hp4 : p ≤ 1/4
  · have hpbound : 2*p^2+p ≤ 3/8 := by
      nlinarith only [hp4, mul_nonneg hp.le (sub_nonneg.mpr hp4)]
    have hfactor : 2*p^2+(1/2-q)^2-q^2 < 0 := by nlinarith only [hpbound, hd]
    have hc : (p^2+(1/2-q)^2)^2-p^2*p^2-q^2*(1/2-q)^2 < 0 := by
      have hz := mul_neg_of_pos_of_neg
        (sq_pos_of_pos (show 0 < 1/2-q by linarith)) hfactor
      rw [show (p^2+(1/2-q)^2)^2-p^2*p^2-q^2*(1/2-q)^2 =
        (1/2-q)^2*(2*p^2+(1/2-q)^2-q^2) by ring]
      exact hz
    have hf := rectangle_negative p q (a^2) (b^2) (p^2) ((1/2-q)^2)
      (sq_pos_of_pos ha) (sq_pos_of_pos hb) haP hbN le_rfl hNq hc
    linarith only [hf, hpsd]
  · have haM : a^2 ≤ (1/2-p)^2 := by nlinarith only [hpa, ha, hp2]
    have hMp : (1/2-p)^2 ≤ p^2 := by nlinarith only [hp4]
    have hg := unit_square_poly_neg (4*(1/2-p)) (4*(1/2-q))
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have hid : 128*(( (1/2-p)^2+(1/2-q)^2)^2-
        p^2*(1/2-p)^2-q^2*(1/2-q)^2) =
        (4*(1/2-p))^2*(4*(1/2-q))^2 + 2*(4*(1/2-p))^3 +
        2*(4*(1/2-q))^3-2*(4*(1/2-p))^2-2*(4*(1/2-q))^2 := by ring
    have hc : ((1/2-p)^2+(1/2-q)^2)^2-
        p^2*(1/2-p)^2-q^2*(1/2-q)^2 < 0 := by linarith only [hg, hid]
    have hf := rectangle_negative p q (a^2) (b^2) ((1/2-p)^2) ((1/2-q)^2)
      (sq_pos_of_pos ha) (sq_pos_of_pos hb) haM hbN hMp hNq hc
    linarith only [hf, hpsd]

/-- Sharp algebraic cap for an ideal quarter-star row. Positive differences
exclude the spurious zero-radius algebraic solution. This is a scalar component,
not a global synchronization theorem. -/
theorem degree_le_five_eighths (p q a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hap : a ≤ p) (hbq : b ≤ q)
    (hpa : p+a ≤ 1/2) (hqb : q+b ≤ 1/2)
    (hpsd : p^2*a^2+q^2*b^2 ≤ (a^2+b^2)^2) : p+q ≤ 5/8 := by
  by_cases hpq : p ≤ q
  · exact ordered_degree_le p q a b ha hb hap hbq hpa hqb hpq hpsd
  · have hs : q^2*b^2+p^2*a^2 ≤ (b^2+a^2)^2 := by nlinarith [hpsd]
    have h := ordered_degree_le q p b a hb ha hbq hap hqb hpa (by linarith) hs
    linarith

/-- Trigonometric-coordinate version with every angle/nondegeneracy hypothesis
explicit. The conclusion follows from the ideal-row Hessian necessary test. -/
theorem degree_le_five_eighths_of_direction (p q r c s : ℝ)
    (hr : 0 < r) (hc : 0 < c) (hs : 0 < s) (hcs : c^2+s^2=1)
    (hp : r*c ≤ p) (hq : r*s ≤ q)
    (hpc : p+r*c ≤ 1/2) (hqs : q+r*s ≤ 1/2)
    (hpsd : p^2*c^2+q^2*s^2 ≤ r^2) : p+q ≤ 5/8 := by
  apply degree_le_five_eighths p q (r*c) (r*s)
    (mul_pos hr hc) (mul_pos hr hs) hp hq hpc hqs
  have hm := mul_le_mul_of_nonneg_left hpsd (sq_nonneg r)
  have he : (r*c)^2+(r*s)^2 = r^2 := by
    calc
      (r*c)^2+(r*s)^2 = r^2*(c^2+s^2) := by ring
      _ = r^2 := by rw [hcs]; ring
  rw [he]
  nlinarith [hm]

private theorem rectangle_defect (p q A B M N δ : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hAM : A ≤ M) (hBN : B ≤ N)
    (hMp : M ≤ p^2) (hNq : N+δ ≤ q^2)
    (hc : (M+N)^2-p^2*M-q^2*N+δ*N ≤ 0) :
    (A+B)^2-p^2*A-q^2*B+δ*B ≤ 0 := by
  have hM : 0 < M := lt_of_lt_of_le hA hAM
  have hN : 0 < N := lt_of_lt_of_le hB hBN
  have h1 : A*B*((M+N)^2-p^2*M-q^2*N+δ*N) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hA.le hB.le) hc
  have h2 : A*(N-B)*(M^2-p^2*M) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact mul_nonneg hA.le (sub_nonneg.mpr hBN)
    · nlinarith only [mul_nonneg hM.le (sub_nonneg.mpr hMp)]
  have h3 : (M-A)*B*(N^2-q^2*N+δ*N) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact mul_nonneg (sub_nonneg.mpr hAM) hB.le
    · nlinarith only [mul_nonneg hN.le (sub_nonneg.mpr hNq)]
  have hid : A*B*((M+N)^2-p^2*M-q^2*N+δ*N) +
      A*(N-B)*(M^2-p^2*M) + (M-A)*B*(N^2-q^2*N+δ*N) =
      M*N*(A*(M-p^2)+B*(N-q^2+δ)+2*A*B) := by ring
  have hm : M*N*(A*(M-p^2)+B*(N-q^2+δ)+2*A*B) ≤ 0 := by
    linarith only [h1,h2,h3,hid]
  have hf : A*(M-p^2)+B*(N-q^2+δ)+2*A*B ≤ 0 :=
    (mul_le_mul_left (mul_pos hM hN)).mp (by simpa using hm)
  nlinarith only [hf, mul_nonneg hA.le (sub_nonneg.mpr hAM),
    mul_nonneg hB.le (sub_nonneg.mpr hBN)]

private theorem ordered_quantitative_defect (p q a b δ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hap : a ≤ p) (hbq : b ≤ q)
    (hpa : p+a ≤ 1/2) (hqb : q+b ≤ 1/2) (hpq : p ≤ q)
    (hδ : δ ≤ 1/8) (hd : 5/8+δ ≤ p+q) :
    δ*b^2 ≤ p^2*a^2+q^2*b^2-(a^2+b^2)^2 := by
  have hp : 0 < p := lt_of_lt_of_le ha hap
  have hq : 0 < q := lt_of_lt_of_le hb hbq
  have hp2 : p < 1/2 := by linarith only [ha,hpa]
  have hq2 : q < 1/2 := by linarith only [hb,hqb]
  have hqδ : 1/4+δ ≤ q := by linarith only [hpq,hd,hδ]
  have haP : a^2 ≤ p^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hap) (add_pos hp ha).le]
  have hbN : b^2 ≤ (1/2-q)^2 := by nlinarith only [hqb,hb,hq2]
  have hNq : (1/2-q)^2+δ ≤ q^2 := by nlinarith only [hqδ]
  by_cases hp4 : p ≤ 1/4
  · have hpbound : 2*p^2+p ≤ 3/8 := by
      nlinarith only [hp4,mul_nonneg hp.le (sub_nonneg.mpr hp4)]
    have hfactor : 2*p^2+(1/2-q)^2-q^2+δ ≤ 0 := by
      nlinarith only [hpbound,hd]
    have hc : (p^2+(1/2-q)^2)^2-p^2*p^2-q^2*(1/2-q)^2+δ*(1/2-q)^2 ≤ 0 := by
      rw [show (p^2+(1/2-q)^2)^2-p^2*p^2-q^2*(1/2-q)^2+δ*(1/2-q)^2 =
        (1/2-q)^2*(2*p^2+(1/2-q)^2-q^2+δ) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hfactor
    have hf := rectangle_defect p q (a^2) (b^2) (p^2) ((1/2-q)^2) δ
      (sq_pos_of_pos ha) (sq_pos_of_pos hb) haP hbN le_rfl hNq hc
    linarith only [hf]
  · have haM : a^2 ≤ (1/2-p)^2 := by nlinarith only [hpa,ha,hp2]
    have hMp : (1/2-p)^2 ≤ p^2 := by nlinarith only [hp4]
    have hNM : (1/2-q)^2 ≤ (1/2-p)^2 := by
      nlinarith only [hpq,hq2,hp2]
    have hz := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr hNM) (sub_nonpos.mpr hMp)
    have hfac : 3*(1/2-p)^2+(1/2-q)^2-p^2-q^2+δ ≤ 0 := by
      have hpform := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ p-1/4 by linarith only [hp4])
        (show p-3/4 ≤ 0 by linarith only [hp2])
      nlinarith only [hd,hpform]
    have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1/2-q)) hfac
    have hc : ((1/2-p)^2+(1/2-q)^2)^2-p^2*(1/2-p)^2-
        q^2*(1/2-q)^2+δ*(1/2-q)^2 ≤ 0 := by
      nlinarith only [hz,hn]
    have hf := rectangle_defect p q (a^2) (b^2) ((1/2-p)^2) ((1/2-q)^2) δ
      (sq_pos_of_pos ha) (sq_pos_of_pos hb) haM hbN hMp hNq hc
    linarith only [hf]

/-- Quantitative scalar defect above the sharp ideal-star threshold.
The cap delta <= 1/8 makes the bound uniform over the ordered capacities. -/
theorem quantitative_defect (p q a b δ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hap : a ≤ p) (hbq : b ≤ q)
    (hpa : p+a ≤ 1/2) (hqb : q+b ≤ 1/2)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1/8) (hd : 5/8+δ ≤ p+q) :
    δ*min (a^2) (b^2) ≤ p^2*a^2+q^2*b^2-(a^2+b^2)^2 := by
  by_cases hpq : p ≤ q
  · exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hδ0)
      (ordered_quantitative_defect p q a b δ ha hb hap hbq hpa hqb hpq hδ hd)
  · have hf := ordered_quantitative_defect q p b a δ hb ha hbq hap hqb hpa
      (by linarith only [hpq]) hδ (by linarith only [hd])
    have hm := mul_le_mul_of_nonneg_left (min_le_left (a^2) (b^2)) hδ0
    nlinarith only [hf,hm]

/-- Unit-direction form of the quantitative ideal-row curvature deficit. -/
theorem quantitative_defect_of_direction (p q r c s δ : ℝ)
    (hr : 0 < r) (hc : 0 < c) (hs : 0 < s) (hcs : c^2+s^2=1)
    (hp : r*c ≤ p) (hq : r*s ≤ q)
    (hpc : p+r*c ≤ 1/2) (hqs : q+r*s ≤ 1/2)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1/8) (hd : 5/8+δ ≤ p+q) :
    δ*min (c^2) (s^2) ≤ p^2*c^2+q^2*s^2-r^2 := by
  have hf := quantitative_defect p q (r*c) (r*s) δ
    (mul_pos hr hc) (mul_pos hr hs) hp hq hpc hqs hδ0 hδ hd
  have he : (r*c)^2+(r*s)^2 = r^2 := by
    calc
      (r*c)^2+(r*s)^2 = r^2*(c^2+s^2) := by ring
      _ = r^2 := by rw [hcs]; ring
  have hmin : min ((r*c)^2) ((r*s)^2) = r^2*min (c^2) (s^2) := by
    rw [mul_pow,mul_pow,mul_min_of_nonneg _ _ (sq_nonneg r)]
  rw [he,hmin] at hf
  apply (mul_le_mul_left (sq_pos_of_pos hr)).mp
  nlinarith only [hf]

end KuramotoCore.IdealStar

#print axioms KuramotoCore.IdealStar.degree_le_five_eighths
#print axioms KuramotoCore.IdealStar.degree_le_five_eighths_of_direction
#print axioms KuramotoCore.IdealStar.quantitative_defect
#print axioms KuramotoCore.IdealStar.quantitative_defect_of_direction
