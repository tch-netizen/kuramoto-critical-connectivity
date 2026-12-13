import RootMass2Margins

namespace KuramotoCore.QuarterKernel.RootMass2
open RootAlgebraicIntervals

theorem beta_uniform_margin (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (v i : Fin 4) : (3:ℝ)≤beta q v i := by
  fin_cases v
  · fin_cases i
    · change (3:ℝ)≤e3046 q
      norm_num [e3046]
    · change (3:ℝ)≤e3047 q
      norm_num [e3047]
    · change (3:ℝ)≤e3048 q
      norm_num [e3048]
    · change (3:ℝ)≤e3049 q
      norm_num [e3049]
  · fin_cases i
    · change (3:ℝ)≤e3101 q
      norm_num [e3101]
    · change (3:ℝ)≤e3102 q
      norm_num [e3102]
    · change (3:ℝ)≤e3103 q
      norm_num [e3103]
    · change (3:ℝ)≤e3104 q
      norm_num [e3104]
  · exact le_trans (by norm_num) (critical_beta_margin q hq i)
  · fin_cases i
    · change (3:ℝ)≤e3266 q
      norm_num [e3266]
    · change (3:ℝ)≤e3267 q
      norm_num [e3267]
    · change (3:ℝ)≤e3268 q
      norm_num [e3268]
    · change (3:ℝ)≤e3269 q
      norm_num [e3269]

theorem scales_upper (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (v : Fin 4) : scales q v≤(2:ℝ) := by
  fin_cases v
  · change e3057 q≤(2:ℝ)
    norm_num [e3057]
  · change e3113 q≤(2:ℝ)
    norm_num [e3113]
  · change e3222 q≤(2:ℝ)
    have h := (h3222 q hq).2
    linarith only [h]
  · change e3278 q≤(2:ℝ)
    norm_num [e3278]

end KuramotoCore.QuarterKernel.RootMass2
#print axioms KuramotoCore.QuarterKernel.RootMass2.beta_uniform_margin
#print axioms KuramotoCore.QuarterKernel.RootMass2.scales_upper
