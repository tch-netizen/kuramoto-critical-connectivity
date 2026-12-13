import CurrentInequality

noncomputable section
namespace KuramotoCore.Round12.Current

/-- Inverse Fourier coordinates of the four hard sector masses. -/
def boxes (x y z : ℝ) : Four :=
  ![(1+2*x+z)/4,(1+2*y-z)/4,(1-2*x+z)/4,(1-2*y-z)/4]

def gap (μ x y z : ℝ) :=
  (1+2*x+z)/4*(μ-(1+2*x+z)/4)-2*((1-2*x+z)/4)*((1-2*y-z)/4)

theorem inverse_boxes (m : Four) (h : m 0+m 1+m 2+m 3=1) :
    boxes (m 0-m 2) (m 1-m 3) (m 0-m 1+m 2-m 3)=m := by
  funext i
  fin_cases i <;> norm_num [boxes] <;> linarith! only [h]

theorem gap_floor {μ x y z : ℝ} (hμ : 6929/10000≤μ) (hx : 0≤x) (hz : -(234/1000)≤z) :
    gap (6929/10000) x y z≤gap μ x y z := by
  unfold gap
  have hp : 0≤1+2*x+z := by linarith only [hx,hz]
  linarith only [mul_nonneg hp (sub_nonneg.mpr hμ)]

theorem tighten {μ x y z D : ℝ} (hμ : 6929/10000≤μ) (hx : 0≤x) (hy : 0≤y)
    (hu : x≤75/1000) (hz : -(234/1000)≤z) (hD : D≤5/1000)
    (hg : gap μ x y z≤140/1000*D) :
    x≤55/1000 := by
  have hf := (gap_floor hμ hx hz).trans hg
  unfold gap at hf
  by_contra! he
  have hc : 0≤1-2*x+z := by linarith only [hu,hz]
  have hp := mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr hu)
  linarith only [hf,hD,he,hp,mul_nonneg hc hy,sq_nonneg (z+(7716/10000-8*x)/2)]

theorem sharp_sum_one {x y z D : ℝ}
    (hu : x≤55/1000) (hv : y≤55/1000)
    (hz : z≤234/1000) (ho : 0≤x-y+z) (hD : D≤5/1000)
    (hg : gap (6929/10000) x y z≤97/1000*D) :
    x+y≤52/1000 := by
  by_contra! he
  have hvv : 0≤2*(2*(6929/10000)-(1:ℝ)-(x+y))-(x-y+z) := by
    linarith only [hu,hv,hz]
  have hs := mul_nonneg hvv ho
  have hp := mul_nonneg (sub_nonneg.mpr he.le) (show 0≤110/1000-(x+y) by
    linarith only [hu,hv])
  unfold gap at hg
  linarith only [hg,hD,hs,hp,he,sq_nonneg (x-y-z)]

theorem sharp_sum {μ x y z D : ℝ} (hμ : 6929/10000≤μ)
    (hx : 0≤x) (hy : 0≤y) (hu : x≤55/1000) (hv : y≤55/1000)
    (hz : |z|≤234/1000) (hD : D≤5/1000)
    (hg : gap μ x y z≤97/1000*D)
    (hg' : gap μ y x (-z)≤97/1000*D) :
    x+y≤52/1000 := by
  obtain ⟨hl,hh⟩ := abs_le.mp hz
  rcases le_total 0 (x-y+z) with ho|ho
  · exact sharp_sum_one hu hv hh ho hD ((gap_floor hμ hx hl).trans hg)
  · rw [add_comm x]
    exact sharp_sum_one hv hu (by linarith only [hl] : -z≤234/1000)
      (by linarith only [ho]) hD ((gap_floor hμ hy (by linarith only [hh])).trans hg')

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.tighten
#print axioms KuramotoCore.Round12.Current.sharp_sum
