import QuarterCycleGate

namespace KuramotoCore.QuarterKernel

/-- A finite signed-cycle PSD condition controls every edge coefficient by
the total trace coefficient; no limiting first-order expansion is needed. -/
theorem four_cycle_psd_coefficient_bound (g0 g1 g2 g3 : ℝ)
    (hPSD : ∀ v0 v1 v2 v3,0≤fourCycleForm g0 g1 g2 g3 v0 v1 v2 v3) :
    0≤g0+g1+g2+g3 ∧
    |g0|≤g0+g1+g2+g3 ∧ |g1|≤g0+g1+g2+g3 ∧
    |g2|≤g0+g1+g2+g3 ∧ |g3|≤g0+g1+g2+g3 := by
  have h0 := hPSD 1 0 0 0
  have h1 := hPSD 0 1 0 0
  have h2 := hPSD 0 0 1 0
  have h3 := hPSD 0 0 0 1
  have hp0 := hPSD 1 1 0 0
  have hp1 := hPSD 0 1 1 0
  have hm0 := hPSD 1 (-1) 0 0
  have hm1 := hPSD 0 1 (-1) 0
  have hm2 := hPSD 0 0 1 (-1)
  have hm3 := hPSD (-1) 0 0 1
  norm_num [fourCycleForm] at h0 h1 h2 h3 hp0 hp1 hm0 hm1 hm2 hm3
  refine ⟨by linarith only [h0,h2],?_,?_,?_,?_⟩
  all_goals apply abs_le.mpr
  all_goals constructor <;> linarith only [h0,h1,h2,h3,hp0,hp1,hm0,hm1,hm2,hm3]

/-- Opposite penalties can be dropped only in the direction that enlarges
the quadratic form; this gives a valid necessary cycle condition. -/
theorem cycle_psd_of_opposite_penalties (g0 g1 g2 g3 a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hPSD : ∀ v0 v1 v2 v3,0≤fourCycleForm g0 g1 g2 g3 v0 v1 v2 v3-
      a*(v0-v2)^2-b*(v1-v3)^2) :
    ∀ v0 v1 v2 v3,0≤fourCycleForm g0 g1 g2 g3 v0 v1 v2 v3 := by
  intro v0 v1 v2 v3
  have h1 := mul_nonneg ha (sq_nonneg (v0-v2))
  have h2 := mul_nonneg hb (sq_nonneg (v1-v3))
  linarith only [hPSD v0 v1 v2 v3,h1,h2]

/-- Approximate cycle curvatures imply quantitative agreement of the four
weighted means. The error hypotheses remain explicit. -/
theorem approximate_weighted_means (M e : Fin 4 → ℝ) (E : ℝ)
    (he : ∀ i,|e i|≤E)
    (hPSD : ∀ v0 v1 v2 v3,0≤fourCycleForm
      (M 0-M 1+e 0) (M 1-M 2+e 1) (M 2-M 3+e 2) (M 3-M 0+e 3)
      v0 v1 v2 v3) :
    ∀ i j,|M i-M j|≤10*E := by
  obtain ⟨hS,h0,h1,h2,h3⟩ := four_cycle_psd_coefficient_bound
    (M 0-M 1+e 0) (M 1-M 2+e 1) (M 2-M 3+e 2) (M 3-M 0+e 3) hPSD
  have he0 := abs_le.mp (he 0)
  have he1 := abs_le.mp (he 1)
  have he2 := abs_le.mp (he 2)
  have he3 := abs_le.mp (he 3)
  have hE : 0≤E := (abs_nonneg (e 0)).trans (he 0)
  have h01 := abs_le.mp h0
  have h12 := abs_le.mp h1
  have h23 := abs_le.mp h2
  have h30 := abs_le.mp h3
  intro i j
  fin_cases i <;> fin_cases j
  · change |M 0-M 0|≤10*E
    apply abs_le.mpr
    constructor <;> linarith only [hE,he0.1,he0.2,he1.1,he1.2,he2.1,he2.2,he3.1,he3.2,
      h01.1,h01.2,h12.1,h12.2,h23.1,h23.2,h30.1,h30.2]
  · change |M 0-M 1|≤10*E
    apply abs_le.mpr
    constructor <;> linarith only [hE,he0.1,he0.2,he1.1,he1.2,he2.1,he2.2,he3.1,he3.2,
      h01.1,h01.2,h12.1,h12.2,h23.1,h23.2,h30.1,h30.2]
  · change |M 0-M 2|≤10*E
    apply abs_le.mpr
    constructor <;> linarith only [hE,he0.1,he0.2,he1.1,he1.2,he2.1,he2.2,he3.1,he3.2,
      h01.1,h01.2,h12.1,h12.2,h23.1,h23.2,h30.1,h30.2]
  · change |M 0-M 3|≤10*E
    apply abs_le.mpr
    constructor <;> linarith only [hE,he0.1,he0.2,he1.1,he1.2,he2.1,he2.2,he3.1,he3.2,
      h01.1,h01.2,h12.1,h12.2,h23.1,h23.2,h30.1,h30.2]
  · change |M 1-M 0|≤10*E
    apply abs_le.mpr
    constructor <;> linarith only [hE,he0.1,he0.2,he1.1,he1.2,he2.1,he2.2,he3.1,he3.2,
      h01.1,h01.2,h12.1,h12.2,h23.1,h23.2,h30.1,h30.2]
  · change |M 1-M 1|≤10*E
    apply abs_le.mpr
    constructor <;> linarith only [hE,he0.1,he0.2,he1.1,he1.2,he2.1,he2.2,he3.1,he3.2,
      h01.1,h01.2,h12.1,h12.2,h23.1,h23.2,h30.1,h30.2]
  · change |M 1-M 2|≤10*E
    apply abs_le.mpr
    constructor <;> linarith only [hE,he0.1,he0.2,he1.1,he1.2,he2.1,he2.2,he3.1,he3.2,
      h01.1,h01.2,h12.1,h12.2,h23.1,h23.2,h30.1,h30.2]
  · change |M 1-M 3|≤10*E
    apply abs_le.mpr
    constructor <;> linarith only [hE,he0.1,he0.2,he1.1,he1.2,he2.1,he2.2,he3.1,he3.2,
      h01.1,h01.2,h12.1,h12.2,h23.1,h23.2,h30.1,h30.2]
  · change |M 2-M 0|≤10*E
    apply abs_le.mpr
    constructor <;> linarith only [hE,he0.1,he0.2,he1.1,he1.2,he2.1,he2.2,he3.1,he3.2,
      h01.1,h01.2,h12.1,h12.2,h23.1,h23.2,h30.1,h30.2]
  · change |M 2-M 1|≤10*E
    apply abs_le.mpr
    constructor <;> linarith only [hE,he0.1,he0.2,he1.1,he1.2,he2.1,he2.2,he3.1,he3.2,
      h01.1,h01.2,h12.1,h12.2,h23.1,h23.2,h30.1,h30.2]
  · change |M 2-M 2|≤10*E
    apply abs_le.mpr
    constructor <;> linarith only [hE,he0.1,he0.2,he1.1,he1.2,he2.1,he2.2,he3.1,he3.2,
      h01.1,h01.2,h12.1,h12.2,h23.1,h23.2,h30.1,h30.2]
  · change |M 2-M 3|≤10*E
    apply abs_le.mpr
    constructor <;> linarith only [hE,he0.1,he0.2,he1.1,he1.2,he2.1,he2.2,he3.1,he3.2,
      h01.1,h01.2,h12.1,h12.2,h23.1,h23.2,h30.1,h30.2]
  · change |M 3-M 0|≤10*E
    apply abs_le.mpr
    constructor <;> linarith only [hE,he0.1,he0.2,he1.1,he1.2,he2.1,he2.2,he3.1,he3.2,
      h01.1,h01.2,h12.1,h12.2,h23.1,h23.2,h30.1,h30.2]
  · change |M 3-M 1|≤10*E
    apply abs_le.mpr
    constructor <;> linarith only [hE,he0.1,he0.2,he1.1,he1.2,he2.1,he2.2,he3.1,he3.2,
      h01.1,h01.2,h12.1,h12.2,h23.1,h23.2,h30.1,h30.2]
  · change |M 3-M 2|≤10*E
    apply abs_le.mpr
    constructor <;> linarith only [hE,he0.1,he0.2,he1.1,he1.2,he2.1,he2.2,he3.1,he3.2,
      h01.1,h01.2,h12.1,h12.2,h23.1,h23.2,h30.1,h30.2]
  · change |M 3-M 3|≤10*E
    apply abs_le.mpr
    constructor <;> linarith only [hE,he0.1,he0.2,he1.1,he1.2,he2.1,he2.2,he3.1,he3.2,
      h01.1,h01.2,h12.1,h12.2,h23.1,h23.2,h30.1,h30.2]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.four_cycle_psd_coefficient_bound
#print axioms KuramotoCore.QuarterKernel.approximate_weighted_means
