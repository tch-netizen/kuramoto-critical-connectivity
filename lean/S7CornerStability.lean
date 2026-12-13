import S7CornerAlgebra

namespace KuramotoCore.S7Corner

def plusSlope (q w t : ℝ) : ℝ := (6*q-3*t+2)*w^2+(8*q-4*t)*w+4*q-2*t-4
def minusSlope (q w t : ℝ) : ℝ := (w+2)*((2*q-t-2)*w+4*q-2*t+4)
def fSlope (q w t : ℝ) : ℝ := (4*q-2*t)*w^2+(8*q-4*t)*w+6*q-3*t+2

theorem slope_bounds {q w t : ℝ} (hql : 13/20≤q) (hqu : q≤3253/5000)
    (hwl : 139/100≤w) (hwu : w≤7/5) (htl : 0≤t) (htu : t≤1/100) :
    15≤plusSlope q w t ∧ plusSlope q w t≤20 ∧
      15≤minusSlope q w t ∧ 0≤fSlope q w t ∧ fSlope q w t≤20 := by
  have hw0 : 0≤w := by linarith
  have hw2l : (139/100:ℝ)^2≤w^2 := by gcongr
  have hw2u : w^2≤(7/5:ℝ)^2 := by gcongr
  have hA0 : 0≤6*q-3*t+2 := by linarith
  have hB0 : 0≤8*q-4*t := by linarith
  have hC0 : 0≤4*q-2*t := by linarith
  have hAlo : (587/100:ℝ)*(139/100)^2≤(6*q-3*t+2)*w^2 := by
    apply mul_le_mul (by linarith) hw2l (by norm_num) hA0
  have hBlo : (129/25:ℝ)*(139/100)≤(8*q-4*t)*w := by
    apply mul_le_mul (by linarith) hwl (by norm_num) hB0
  have hAup : (6*q-3*t+2)*w^2≤6*(7/5:ℝ)^2 := by
    apply mul_le_mul (by linarith) hw2u (sq_nonneg _) (by norm_num)
  have hBup : (8*q-4*t)*w≤(21/4:ℝ)*(7/5) := by
    apply mul_le_mul (by linarith) hwu hw0 (by norm_num)
  have hCup : (4*q-2*t)*w^2≤3*(7/5:ℝ)^2 := by
    apply mul_le_mul (by linarith) hw2u (sq_nonneg _) (by norm_num)
  have hinner : 5≤(2*q-t-2)*w+4*q-2*t+4 := by
    have hp := mul_nonneg (show 0≤2*q-t-2+71/100 by linarith) hw0
    nlinarith only [hp,hwu,hql,htu]
  have hminus : (15:ℝ)≤(w+2)*((2*q-t-2)*w+4*q-2*t+4) := by
    calc
      15=3*5 := by norm_num
      _≤(w+2)*((2*q-t-2)*w+4*q-2*t+4) := by
        apply mul_le_mul (by linarith) hinner (by norm_num) (by linarith)
  have hfn : 0≤(4*q-2*t)*w^2 := mul_nonneg hC0 (sq_nonneg _)
  have hbn : 0≤(8*q-4*t)*w := mul_nonneg hB0 hw0
  unfold plusSlope minusSlope fSlope
  refine ⟨?_,?_,hminus,?_,?_⟩
  · linarith only [hAlo,hBlo,hql,htu]
  · linarith only [hAup,hBup,hqu,htl]
  · linarith only [hfn,hbn,hql,htu]
  · linarith only [hCup,hBup,hqu,htl]

theorem b33_lower {q w : ℝ} (hql : 16/25≤q) (hqu : q≤3253/5000)
    (hwl : 139/100≤w) (hwu : w≤7/5) : (14:ℝ)<b33 q w := by
  have hq0 : 0≤q := by linarith
  have hw0 : 0≤w := by linarith
  have hq2 : q^2≤(4/9:ℝ) := by
    calc
      q^2≤(2/3:ℝ)^2 := by gcongr; linarith
      _=4/9 := by norm_num
  have hw2 : w^2≤(2:ℝ) := by
    have h : w^2≤(7/5:ℝ)^2 := by gcongr
    norm_num at h
    linarith
  have hq2w2 : q^2*w^2≤(4/9:ℝ)*2 :=
    mul_le_mul hq2 hw2 (sq_nonneg _) (by norm_num)
  have hq2w : q^2*w≤(4/9:ℝ)*(3/2) :=
    mul_le_mul hq2 (by linarith) hw0 (by norm_num)
  unfold b33
  nlinarith only [hq2w2,hq2w,hq2,hql,hwl]

theorem leading_minors_positive {q w t : ℝ} (hql : 13/20≤q) (hqu : q≤3253/5000)
    (hwl : 139/100≤w) (hwu : w≤7/5) (ht : 0<t) (htu : t≤1/100)
    (hf : f q w=0) (he : e q w=0) :
    0<f (q-t) w+e (q-t) w ∧ 0<f (q-t) w-e (q-t) w ∧
      0<b33 (q-t) w*(f (q-t) w-e (q-t) w)-f (q-t) w*(f (q-t) w+e (q-t) w) := by
  obtain ⟨hpl,hpu,hml,hfl,hfu⟩ := slope_bounds hql hqu hwl hwu ht.le htu
  have hp := plus_difference q w t
  have hm := minus_difference q w t
  have hff := f_difference q w t
  rw [hf,he] at hp hm
  rw [hf] at hff
  change (f (q-t) w+e (q-t) w)-(0+0)=t*plusSlope q w t at hp
  change (f (q-t) w-e (q-t) w)-(0-0)=t*minusSlope q w t at hm
  change f (q-t) w-0=t*fSlope q w t at hff
  have hpl' := mul_le_mul_of_nonneg_left hpl ht.le
  have hpu' := mul_le_mul_of_nonneg_left hpu ht.le
  have hml' := mul_le_mul_of_nonneg_left hml ht.le
  have hfl' := mul_le_mul_of_nonneg_left hfl ht.le
  have hfu' := mul_le_mul_of_nonneg_left hfu ht.le
  have hP : 15*t≤f (q-t) w+e (q-t) w := by nlinarith only [hp,hpl']
  have hPu : f (q-t) w+e (q-t) w≤20*t := by nlinarith only [hp,hpu']
  have hM : 15*t≤f (q-t) w-e (q-t) w := by nlinarith only [hm,hml']
  have hF : 0≤f (q-t) w := by nlinarith only [hff,hfl']
  have hFu : f (q-t) w≤20*t := by nlinarith only [hff,hfu']
  have hB := b33_lower (by linarith : 16/25≤q-t) (by linarith : q-t≤3253/5000) hwl hwu
  have hprod : f (q-t) w*(f (q-t) w+e (q-t) w)≤(20*t)*(20*t) :=
    mul_le_mul hFu hPu (by linarith) (by linarith)
  have hbig : 14*(15*t)≤b33 (q-t) w*(f (q-t) w-e (q-t) w) :=
    mul_le_mul hB.le hM (by linarith) (by linarith)
  have hsmall := mul_nonneg ht.le (show 0≤1/100-t by linarith)
  refine ⟨by linarith,by linarith,?_⟩
  nlinarith only [hprod,hbig,hsmall,ht]

end KuramotoCore.S7Corner

#print axioms KuramotoCore.S7Corner.leading_minors_positive
