import RootMass1Margins

namespace KuramotoCore.QuarterKernel.RootMass1
open RootAlgebraicIntervals

theorem beta_uniform_margin (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (v i : Fin 4) : (3:ℝ)≤beta q v i := by
  fin_cases v
  · fin_cases i
    · change (3:ℝ)≤e1704 q
      norm_num [e1704]
    · change (3:ℝ)≤e1705 q
      norm_num [e1705]
    · change (3:ℝ)≤e1706 q
      norm_num [e1706]
    · change (3:ℝ)≤e1707 q
      norm_num [e1707]
  · fin_cases i
    · change (3:ℝ)≤e1760 q
      norm_num [e1760]
    · change (3:ℝ)≤e1761 q
      norm_num [e1761]
    · change (3:ℝ)≤e1762 q
      norm_num [e1762]
    · change (3:ℝ)≤e1763 q
      norm_num [e1763]
  · exact le_trans (by norm_num) (critical_beta_margin q hq i)
  · fin_cases i
    · change (3:ℝ)≤e1873 q
      norm_num [e1873]
    · change (3:ℝ)≤e1874 q
      norm_num [e1874]
    · change (3:ℝ)≤e1875 q
      norm_num [e1875]
    · change (3:ℝ)≤e1876 q
      norm_num [e1876]

theorem scales_upper (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (v : Fin 4) : scales q v≤(2:ℝ) := by
  fin_cases v
  · change e1716 q≤(2:ℝ)
    norm_num [e1716]
  · change e1772 q≤(2:ℝ)
    norm_num [e1772]
  · change e330 q≤(2:ℝ)
    have h := (h330 q hq).2
    linarith only [h]
  · change e1885 q≤(2:ℝ)
    norm_num [e1885]

end KuramotoCore.QuarterKernel.RootMass1
#print axioms KuramotoCore.QuarterKernel.RootMass1.beta_uniform_margin
#print axioms KuramotoCore.QuarterKernel.RootMass1.scales_upper
