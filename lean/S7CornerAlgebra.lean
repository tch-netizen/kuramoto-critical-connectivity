import S7Algebra

namespace KuramotoCore.S7Corner

def f (q w : ℝ) : ℝ := -2*q^2*w^2-4*q^2*w-3*q^2-2*q+4*w+1
def e (q w : ℝ) : ℝ := -(q+1)^2*w^2+q^2+6*q+1
noncomputable def u13 (q w : ℝ) : ℝ := (2*q^2*w^2+2*q^2*w-q^2-6*q+4*w^2-2*w+3)/2
def b33 (q w : ℝ) : ℝ := -6*q^2*w^2-4*q^2*w-q^2+10*q+4*w+11
noncomputable def wAt (q : ℝ) : ℝ :=
  (5*q^4+20*q^3+8*q^2-1)/(4*(1-q)*(q+1)^3)

theorem f_at_wAt (q : ℝ) (hqm : q≠1) (hqp : q≠-1) :
    f q (wAt q)= -q^2*S7Algebra.polynomial q/(8*(q-1)^2*(q+1)^6) := by
  have hm : 1-q≠0 := by intro h; apply hqm; linarith
  have hp : q+1≠0 := by intro h; apply hqp; linarith
  have hm' : q-1≠0 := sub_ne_zero.mpr hqm
  unfold f wAt S7Algebra.polynomial
  field_simp
  ring

theorem e_at_wAt (q : ℝ) (hqm : q≠1) (hqp : q≠-1) :
    e q (wAt q)= -S7Algebra.polynomial q/(16*(q-1)^2*(q+1)^4) := by
  have hm : 1-q≠0 := by intro h; apply hqm; linarith
  have hp : q+1≠0 := by intro h; apply hqp; linarith
  have hm' : q-1≠0 := sub_ne_zero.mpr hqm
  unfold e wAt S7Algebra.polynomial
  field_simp
  ring

theorem wAt_bounds {q : ℝ} (hl : 13/20≤q) (hu : q≤3253/5000) :
    (139/100:ℝ)<wAt q ∧ wAt q<7/5 := by
  have hq : 0≤q := by linarith
  have h2l : (13/20:ℝ)^2≤q^2 := by gcongr
  have h3l : (13/20:ℝ)^3≤q^3 := by gcongr
  have h4l : (13/20:ℝ)^4≤q^4 := by gcongr
  have h2u : q^2≤(3253/5000:ℝ)^2 := by gcongr
  have h3u : q^3≤(3253/5000:ℝ)^3 := by gcongr
  have h4u : q^4≤(3253/5000:ℝ)^4 := by gcongr
  have hqm : 0<1-q := by linarith
  have hqp : 0<q+1 := by linarith
  have hd : 0<4*(1-q)*(q+1)^3 := by positivity
  unfold wAt
  constructor
  · apply (lt_div_iff₀ hd).mpr
    nlinarith only [h2l,h3l,h4l,hu]
  · apply (div_lt_iff₀ hd).mpr
    nlinarith only [h2u,h3u,h4u,hl]

theorem root_corner {q : ℝ} (hq : 0<q) (hP : S7Algebra.polynomial q=0) :
    f q (wAt q)=0 ∧ e q (wAt q)=0 ∧ (139/100:ℝ)<wAt q ∧ wAt q<7/5 := by
  obtain ⟨hl,hu⟩ := S7Algebra.root_rational_bounds hq hP
  have hn1 : q≠1 := by linarith
  have hnm1 : q≠-1 := by linarith
  have hw := wAt_bounds (by linarith : 13/20≤q) (by linarith : q≤3253/5000)
  refine ⟨?_,?_,hw⟩
  · rw [f_at_wAt q hn1 hnm1,hP]; ring
  · rw [e_at_wAt q hn1 hnm1,hP]; ring

theorem plus_difference (q w t : ℝ) :
    (f (q-t) w+e (q-t) w)-(f q w+e q w)=
      t*((6*q-3*t+2)*w^2+(8*q-4*t)*w+4*q-2*t-4) := by
  unfold f e
  ring

theorem minus_difference (q w t : ℝ) :
    (f (q-t) w-e (q-t) w)-(f q w-e q w)=
      t*((w+2)*((2*q-t-2)*w+4*q-2*t+4)) := by
  unfold f e
  ring

theorem f_difference (q w t : ℝ) :
    f (q-t) w-f q w=t*((4*q-2*t)*w^2+(8*q-4*t)*w+6*q-3*t+2) := by
  unfold f
  ring

end KuramotoCore.S7Corner

#print axioms KuramotoCore.S7Corner.root_corner
#print axioms KuramotoCore.S7Corner.plus_difference
