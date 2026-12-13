import S7Modes
import S7SchurPositive

namespace KuramotoCore.S7Analytic

noncomputable def twistA (q w : ℝ) (y : Fin 6→ℝ) : ℝ :=
  ((w-1)-q*(1+w))*(y 0-y 1)+(1+q)*y 0
noncomputable def twistB (q w : ℝ) (y : Fin 6→ℝ) : ℝ :=
  ((1-w)-q*(1+w))*(y 0-y 2)
noncomputable def twistC (q w : ℝ) (y : Fin 6→ℝ) : ℝ :=
  ((w-1)-q*(1+w))*(y 1-y 2)-(1+q)*y 2

noncomputable def leading (q w : ℝ) (y : Fin 6→ℝ) : ℝ :=
  (1/(7+q))^2*(S7Corner.reduced q w (y 0) (y 1) (y 2)+
    (y 3-twistA q w y)^2+(y 4-twistB q w y)^2+(y 5-twistC q w y)^2)

set_option maxHeartbeats 2000000 in
theorem preScaledForm_zero {q : ℝ} (hq : 0<q) (w : ℝ) (y : Fin 6→ℝ) :
    preScaledForm q w 0 y=leading q w y := by
  have hd : 7+q≠0 := by positivity
  have hd1 : 1+q≠0 := by positivity
  let a : ℝ := 1/(7+q)
  have hm : mass q=![a,a,a,a,a,a,(1+q)*a] := by
    funext i
    fin_cases i <;> simp [mass,a]
    ring
  change preScaledForm q w 0 y=a^2*(S7Corner.reduced q w (y 0) (y 1) (y 2)+
    (y 3-twistA q w y)^2+(y 4-twistB q w y)^2+(y 5-twistC q w y)^2)
  simp [preScaledForm,preScaledTerm,internalCode,neighborCode,cosine,scaledCosine,scaledD,scaledE,
    sinSlopeA,sinSlopeB,directionCos,directionSin,S7Physical.stereoCos,S7Physical.stereoSin,
    baseDensity,slopeDensity,A1,A2,S7Corner.u13,hm,groupValue,breathing,twistA,twistB,twistC,
    S7Corner.reduced,Fin.sum_univ_succ]
  field_simp [hd1]
  ring

theorem leading_positive {q w : ℝ} (hq : 0<q)
    (hP : 0<S7Corner.f q w+S7Corner.e q w) (hM : 0<S7Corner.f q w-S7Corner.e q w)
    (hB : 0<S7Corner.b33 q w*(S7Corner.f q w-S7Corner.e q w)-
      S7Corner.f q w*(S7Corner.f q w+S7Corner.e q w))
    (y : Fin 6→ℝ) (hn : ∃ i, y i≠0) : 0<leading q w y := by
  have ha : 0<(1/(7+q):ℝ)^2 := by positivity
  by_cases hη : y 0≠0 ∨ y 1≠0 ∨ y 2≠0
  · have hr := S7Corner.reduced_positive hP hM hB hη
    unfold leading
    apply mul_pos ha
    nlinarith [sq_nonneg (y 3-twistA q w y),sq_nonneg (y 4-twistB q w y),sq_nonneg (y 5-twistC q w y)]
  · push_neg at hη
    have hb : y 3≠0 ∨ y 4≠0 ∨ y 5≠0 := by
      by_contra h
      push_neg at h
      obtain ⟨i,hi⟩ := hn
      fin_cases i <;> simp_all
    have hs : 0<(y 3)^2+(y 4)^2+(y 5)^2 := by
      rcases hb with h | h | h
      · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (y 4),sq_nonneg (y 5)]
      · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (y 3),sq_nonneg (y 5)]
      · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (y 3),sq_nonneg (y 4)]
    simpa [leading,twistA,twistB,twistC,hη.1,hη.2.1,hη.2.2,S7Corner.reduced] using mul_pos ha hs

end KuramotoCore.S7Analytic

#print axioms KuramotoCore.S7Analytic.preScaledForm_zero
#print axioms KuramotoCore.S7Analytic.leading_positive
