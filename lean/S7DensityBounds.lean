import S7FullScaled

open Filter Topology

namespace KuramotoCore.S7Analytic

theorem u13_bounds {q w : ℝ} (hql : 16/25≤q) (hqu : q≤3253/5000)
    (hwl : 139/100≤w) (hwu : w≤7/5) : 79/25 < S7Corner.u13 q w ∧ S7Corner.u13 q w < 7/2 := by
  have hq2l : (256/625:ℝ)≤q^2 := by nlinarith
  have hq2u : q^2≤(53/125:ℝ) := by nlinarith
  have hw2l : (19321/10000:ℝ)≤w^2 := by nlinarith
  have hw2u : w^2≤(49/25:ℝ) := by nlinarith
  have hq2w2l := mul_le_mul hq2l hw2l (by norm_num : (0:ℝ)≤19321/10000) (sq_nonneg q)
  have hq2w2u := mul_le_mul hq2u hw2u (sq_nonneg w) (by norm_num : (0:ℝ)≤53/125)
  have hq2wl := mul_le_mul hq2l hwl (by norm_num : (0:ℝ)≤139/100) (sq_nonneg q)
  have hq2wu := mul_le_mul hq2u hwu (by linarith) (by norm_num : (0:ℝ)≤53/125)
  unfold S7Corner.u13
  constructor <;> nlinarith

theorem slope_bounds {q w : ℝ} (hql : 16/25≤q) (hqu : q≤3253/5000)
    (hwl : 139/100≤w) (hwu : w≤7/5) : A1 q w < 9/5 ∧ A2 q w < 19/10 := by
  obtain ⟨hul,huu⟩ := u13_bounds hql hqu hwl hwu
  have hw2l : (19321/10000:ℝ)≤w^2 := by nlinarith
  have hw2u : w^2≤(49/25:ℝ) := by nlinarith
  unfold A1 A2
  constructor <;> nlinarith

theorem full_slope_negative {q w : ℝ} (hql : 16/25≤q) (hqu : q≤3253/5000)
    (hwl : 139/100≤w) (hwu : w≤7/5)
    (i j : Fin 7) (hn : neighborCode i j=1) (hb : baseDensity q i j=1) :
    slopeDensity q w i j < 0 := by
  obtain ⟨h1,h2⟩ := slope_bounds hql hqu hwl hwu
  have hq : 0 < 1+q := by linarith
  have hq1 : q≠1 := by linarith
  have ha : A1 q w-19/10 < 0 := by linarith
  have hc : (A1 q w+2-2*(19/10))/(1+q)<0 := div_neg_of_neg_of_pos (by linarith) hq
  have hd : (A2 q w-2-2*(19/10))/(1+q)<0 := div_neg_of_neg_of_pos (by linarith) hq
  fin_cases i <;> fin_cases j <;> simp [neighborCode,baseDensity,hq1] at hn hb
  all_goals simp only [slopeDensity,Matrix.cons_val_zero,Matrix.cons_val_succ]
  all_goals first | exact ha | exact hc | exact hd | norm_num

theorem density_off_neighbor {q : ℝ} (hq : 0 < q) (w h : ℝ) (i j : Fin 7)
    (hn : neighborCode i j≠1) : density q w h i j=baseDensity q i j := by
  rw [density,repair_eq_scaled hq,scaledRepair_off_neighbor q w h i j hn]
  fin_cases i <;> fin_cases j <;> simp [neighborCode] at hn
  all_goals simp [preliminary,slopeDensity]

theorem eventually_lt_of_deriv_neg {f : ℝ→ℝ} {a : ℝ}
    (hf : HasDerivAt f a 0) (ha : a < 0) :
    ∀ᶠ h in 𝓝 (0:ℝ), 0 < h → f h < f 0 := by
  have hd : ContinuousAt (dslope f 0) 0 := continuousAt_dslope_same.mpr hf.differentiableAt
  have hneg : dslope f 0 0 < 0 := by simpa [dslope_same,hf.deriv] using ha
  have he : ∀ᶠ h in 𝓝 (0:ℝ), dslope f 0 h < 0 := hd.eventually (gt_mem_nhds hneg)
  filter_upwards [he] with h hh hp
  have hid := sub_smul_dslope f 0 h
  simp only [sub_zero,smul_eq_mul] at hid
  have hprod := mul_neg_of_pos_of_neg hp hh
  linarith

theorem eventually_density_bounds {q w : ℝ} (hql : 16/25≤q) (hqu : q≤3253/5000)
    (hwl : 139/100≤w) (hwu : w≤7/5) :
    ∀ᶠ h in 𝓝 (0:ℝ), 0 < h → ∀ i j, 0≤density q w h i j ∧ density q w h i j≤1 := by
  have hq : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have he (i j : Fin 7) : ∀ᶠ h in 𝓝 (0:ℝ), 0 < h →
      0≤density q w h i j ∧ density q w h i j≤1 := by
    by_cases hn : neighborCode i j=1
    · have hb : baseDensity q i j=1 ∨ baseDensity q i j=q := by
        fin_cases i <;> fin_cases j <;> norm_num [neighborCode,baseDensity] at hn ⊢
      have hc := (density_hasDerivAt hq w i j).continuousAt
      have hpos : 0 < density q w 0 i j := by
        rw [density_zero hq]
        rcases hb with hb | hb <;> rw [hb]
        · norm_num
        · exact hq
      have hl : ∀ᶠ h in 𝓝 (0:ℝ), 0 < density q w h i j := hc.eventually (lt_mem_nhds hpos)
      rcases hb with hb | hb
      · have hu := eventually_lt_of_deriv_neg (density_hasDerivAt hq w i j)
          (full_slope_negative hql hqu hwl hwu i j hn hb)
        filter_upwards [hl,hu] with h hl hu hp
        refine ⟨hl.le,?_⟩
        simpa [density_zero hq,hb] using (hu hp).le
      · have hupper : density q w 0 i j < 1 := by rw [density_zero hq,hb]; exact hq1
        have hu : ∀ᶠ h in 𝓝 (0:ℝ), density q w h i j < 1 := hc.eventually (gt_mem_nhds hupper)
        filter_upwards [hl,hu] with h hl hu hp
        exact ⟨hl.le,hu.le⟩
    · filter_upwards [] with h hp
      rw [density_off_neighbor hq w h i j hn]
      fin_cases i <;> fin_cases j <;> norm_num [neighborCode,baseDensity] at hn ⊢
  have hall : ∀ᶠ h in 𝓝 (0:ℝ), ∀ i j, 0 < h →
      0≤density q w h i j ∧ density q w h i j≤1 :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (he i))
  filter_upwards [hall] with h hh hp i j
  exact hh i j hp

end KuramotoCore.S7Analytic

#print axioms KuramotoCore.S7Analytic.eventually_density_bounds
