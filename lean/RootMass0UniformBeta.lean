import RootMass0Margins

namespace KuramotoCore.QuarterKernel.RootMass0
open RootAlgebraicIntervals

theorem beta_uniform_margin (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (v i : Fin 4) : (3:ℝ)≤beta q v i := by
  fin_cases v
  · fin_cases i
    · change (3:ℝ)≤e122 q
      norm_num [e122]
    · change (3:ℝ)≤e123 q
      norm_num [e123]
    · change (3:ℝ)≤e124 q
      norm_num [e124]
    · change (3:ℝ)≤e125 q
      norm_num [e125]
  · fin_cases i
    · change (3:ℝ)≤e179 q
      norm_num [e179]
    · change (3:ℝ)≤e180 q
      norm_num [e180]
    · change (3:ℝ)≤e181 q
      norm_num [e181]
    · change (3:ℝ)≤e182 q
      norm_num [e182]
  · exact le_trans (by norm_num) (critical_beta_margin q hq i)
  · fin_cases i
    · change (3:ℝ)≤e374 q
      norm_num [e374]
    · change (3:ℝ)≤e375 q
      norm_num [e375]
    · change (3:ℝ)≤e376 q
      norm_num [e376]
    · change (3:ℝ)≤e377 q
      norm_num [e377]

theorem scales_upper (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (v : Fin 4) : scales q v≤(2:ℝ) := by
  fin_cases v
  · change e134 q≤(2:ℝ)
    norm_num [e134]
  · change e191 q≤(2:ℝ)
    norm_num [e191]
  · change e330 q≤(2:ℝ)
    have h := (h330 q hq).2
    linarith only [h]
  · change e386 q≤(2:ℝ)
    norm_num [e386]

end KuramotoCore.QuarterKernel.RootMass0
#print axioms KuramotoCore.QuarterKernel.RootMass0.beta_uniform_margin
#print axioms KuramotoCore.QuarterKernel.RootMass0.scales_upper
