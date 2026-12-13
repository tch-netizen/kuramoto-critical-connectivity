import RootStrayIdentities0
import RootResponseIntervals

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootResponseBounds0
open RootMass0

theorem cos_vertex_entry_bound (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) (i j : Fin 5) : |cosMatrix q v i j|≤2 := by
  fin_cases v
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e92 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e92]
      · change |RootAlgebraicIntervals.e93 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e93]
      · change |RootAlgebraicIntervals.e94 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e94]
      · change |RootAlgebraicIntervals.e95 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e95]
      · change |RootAlgebraicIntervals.e96 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e96]
    · fin_cases j
      · change |RootAlgebraicIntervals.e93 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e93]
      · change |RootAlgebraicIntervals.e97 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e97]
      · change |RootAlgebraicIntervals.e98 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e98]
      · change |RootAlgebraicIntervals.e99 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e99]
      · change |RootAlgebraicIntervals.e100 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e100]
    · fin_cases j
      · change |RootAlgebraicIntervals.e94 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e94]
      · change |RootAlgebraicIntervals.e98 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e98]
      · change |RootAlgebraicIntervals.e101 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e101]
      · change |RootAlgebraicIntervals.e102 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e102]
      · change |RootAlgebraicIntervals.e103 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e103]
    · fin_cases j
      · change |RootAlgebraicIntervals.e95 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e95]
      · change |RootAlgebraicIntervals.e99 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e99]
      · change |RootAlgebraicIntervals.e102 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e102]
      · change |RootAlgebraicIntervals.e104 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e104]
      · change |RootAlgebraicIntervals.e105 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e105]
    · fin_cases j
      · change |RootAlgebraicIntervals.e96 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e96]
      · change |RootAlgebraicIntervals.e100 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e100]
      · change |RootAlgebraicIntervals.e103 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e103]
      · change |RootAlgebraicIntervals.e105 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e105]
      · change |RootAlgebraicIntervals.e106 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e106]
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e149 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e149]
      · change |RootAlgebraicIntervals.e150 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e150]
      · change |RootAlgebraicIntervals.e151 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e151]
      · change |RootAlgebraicIntervals.e152 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e152]
      · change |RootAlgebraicIntervals.e153 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e153]
    · fin_cases j
      · change |RootAlgebraicIntervals.e150 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e150]
      · change |RootAlgebraicIntervals.e154 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e154]
      · change |RootAlgebraicIntervals.e155 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e155]
      · change |RootAlgebraicIntervals.e156 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e156]
      · change |RootAlgebraicIntervals.e157 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e157]
    · fin_cases j
      · change |RootAlgebraicIntervals.e151 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e151]
      · change |RootAlgebraicIntervals.e155 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e155]
      · change |RootAlgebraicIntervals.e158 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e158]
      · change |RootAlgebraicIntervals.e159 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e159]
      · change |RootAlgebraicIntervals.e160 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e160]
    · fin_cases j
      · change |RootAlgebraicIntervals.e152 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e152]
      · change |RootAlgebraicIntervals.e156 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e156]
      · change |RootAlgebraicIntervals.e159 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e159]
      · change |RootAlgebraicIntervals.e161 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e161]
      · change |RootAlgebraicIntervals.e162 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e162]
    · fin_cases j
      · change |RootAlgebraicIntervals.e153 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e153]
      · change |RootAlgebraicIntervals.e157 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e157]
      · change |RootAlgebraicIntervals.e160 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e160]
      · change |RootAlgebraicIntervals.e162 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e162]
      · change |RootAlgebraicIntervals.e163 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e163]
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e208 q|≤2
        have h := RootAlgebraicIntervals.h208 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e226 q|≤2
        have h := RootAlgebraicIntervals.h226 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e227 q|≤2
        have h := RootAlgebraicIntervals.h227 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e226 q|≤2
        have h := RootAlgebraicIntervals.h226 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e209 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e209]
    · fin_cases j
      · change |RootAlgebraicIntervals.e228 q|≤2
        have h := RootAlgebraicIntervals.h228 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e230 q|≤2
        have h := RootAlgebraicIntervals.h230 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e231 q|≤2
        have h := RootResponseIntervals.h231 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e230 q|≤2
        have h := RootAlgebraicIntervals.h230 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e229 q|≤2
        have h := RootResponseIntervals.h229 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e232 q|≤2
        have h := RootAlgebraicIntervals.h232 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e234 q|≤2
        have h := RootResponseIntervals.h234 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e235 q|≤2
        have h := RootAlgebraicIntervals.h235 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e234 q|≤2
        have h := RootResponseIntervals.h234 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e233 q|≤2
        have h := RootResponseIntervals.h233 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e228 q|≤2
        have h := RootAlgebraicIntervals.h228 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e230 q|≤2
        have h := RootAlgebraicIntervals.h230 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e231 q|≤2
        have h := RootResponseIntervals.h231 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e230 q|≤2
        have h := RootAlgebraicIntervals.h230 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e229 q|≤2
        have h := RootResponseIntervals.h229 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e209 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e209]
      · change |RootAlgebraicIntervals.e236 q|≤2
        have h := RootResponseIntervals.h236 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e237 q|≤2
        have h := RootResponseIntervals.h237 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e236 q|≤2
        have h := RootResponseIntervals.h236 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e210 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e210]
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e344 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e344]
      · change |RootAlgebraicIntervals.e345 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e345]
      · change |RootAlgebraicIntervals.e346 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e346]
      · change |RootAlgebraicIntervals.e347 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e347]
      · change |RootAlgebraicIntervals.e348 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e348]
    · fin_cases j
      · change |RootAlgebraicIntervals.e345 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e345]
      · change |RootAlgebraicIntervals.e349 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e349]
      · change |RootAlgebraicIntervals.e350 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e350]
      · change |RootAlgebraicIntervals.e351 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e351]
      · change |RootAlgebraicIntervals.e352 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e352]
    · fin_cases j
      · change |RootAlgebraicIntervals.e346 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e346]
      · change |RootAlgebraicIntervals.e350 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e350]
      · change |RootAlgebraicIntervals.e353 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e353]
      · change |RootAlgebraicIntervals.e354 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e354]
      · change |RootAlgebraicIntervals.e355 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e355]
    · fin_cases j
      · change |RootAlgebraicIntervals.e347 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e347]
      · change |RootAlgebraicIntervals.e351 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e351]
      · change |RootAlgebraicIntervals.e354 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e354]
      · change |RootAlgebraicIntervals.e356 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e356]
      · change |RootAlgebraicIntervals.e357 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e357]
    · fin_cases j
      · change |RootAlgebraicIntervals.e348 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e348]
      · change |RootAlgebraicIntervals.e352 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e352]
      · change |RootAlgebraicIntervals.e355 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e355]
      · change |RootAlgebraicIntervals.e357 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e357]
      · change |RootAlgebraicIntervals.e358 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e358]

theorem cos_vertex_column_bound (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) (i : Fin 5) : |cosMatrix q v i 0|≤1 := by
  fin_cases v
  · fin_cases i
    · change |RootAlgebraicIntervals.e92 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e92]
    · change |RootAlgebraicIntervals.e93 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e93]
    · change |RootAlgebraicIntervals.e94 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e94]
    · change |RootAlgebraicIntervals.e95 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e95]
    · change |RootAlgebraicIntervals.e96 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e96]
  · fin_cases i
    · change |RootAlgebraicIntervals.e149 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e149]
    · change |RootAlgebraicIntervals.e150 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e150]
    · change |RootAlgebraicIntervals.e151 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e151]
    · change |RootAlgebraicIntervals.e152 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e152]
    · change |RootAlgebraicIntervals.e153 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e153]
  · fin_cases i
    · change |RootAlgebraicIntervals.e208 q|≤1
      have h := RootAlgebraicIntervals.h208 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e228 q|≤1
      have h := RootAlgebraicIntervals.h228 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e232 q|≤1
      have h := RootAlgebraicIntervals.h232 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e228 q|≤1
      have h := RootAlgebraicIntervals.h228 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e209 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e209]
  · fin_cases i
    · change |RootAlgebraicIntervals.e344 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e344]
    · change |RootAlgebraicIntervals.e345 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e345]
    · change |RootAlgebraicIntervals.e346 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e346]
    · change |RootAlgebraicIntervals.e347 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e347]
    · change |RootAlgebraicIntervals.e348 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e348]

theorem cos_vertex_row_bound (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) (j : Fin 5) : |cosMatrix q v 0 j|≤1 := by
  fin_cases v
  · fin_cases j
    · change |RootAlgebraicIntervals.e92 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e92]
    · change |RootAlgebraicIntervals.e93 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e93]
    · change |RootAlgebraicIntervals.e94 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e94]
    · change |RootAlgebraicIntervals.e95 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e95]
    · change |RootAlgebraicIntervals.e96 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e96]
  · fin_cases j
    · change |RootAlgebraicIntervals.e149 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e149]
    · change |RootAlgebraicIntervals.e150 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e150]
    · change |RootAlgebraicIntervals.e151 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e151]
    · change |RootAlgebraicIntervals.e152 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e152]
    · change |RootAlgebraicIntervals.e153 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e153]
  · fin_cases j
    · change |RootAlgebraicIntervals.e208 q|≤1
      have h := RootAlgebraicIntervals.h208 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e226 q|≤1
      have h := RootAlgebraicIntervals.h226 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e227 q|≤1
      have h := RootAlgebraicIntervals.h227 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e226 q|≤1
      have h := RootAlgebraicIntervals.h226 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e209 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e209]
  · fin_cases j
    · change |RootAlgebraicIntervals.e344 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e344]
    · change |RootAlgebraicIntervals.e345 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e345]
    · change |RootAlgebraicIntervals.e346 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e346]
    · change |RootAlgebraicIntervals.e347 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e347]
    · change |RootAlgebraicIntervals.e348 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e348]

theorem sin_vertex_entry_bound (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) (i j : Fin 5) : |sinMatrix q v i j|≤2 := by
  fin_cases v
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e107 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e107]
      · change |RootAlgebraicIntervals.e108 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e108]
      · change |RootAlgebraicIntervals.e109 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e109]
      · change |RootAlgebraicIntervals.e110 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e110]
      · change |RootAlgebraicIntervals.e111 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e111]
    · fin_cases j
      · change |RootAlgebraicIntervals.e108 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e108]
      · change |RootAlgebraicIntervals.e112 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e112]
      · change |RootAlgebraicIntervals.e113 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e113]
      · change |RootAlgebraicIntervals.e114 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e114]
      · change |RootAlgebraicIntervals.e115 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e115]
    · fin_cases j
      · change |RootAlgebraicIntervals.e109 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e109]
      · change |RootAlgebraicIntervals.e113 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e113]
      · change |RootAlgebraicIntervals.e116 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e116]
      · change |RootAlgebraicIntervals.e117 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e117]
      · change |RootAlgebraicIntervals.e118 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e118]
    · fin_cases j
      · change |RootAlgebraicIntervals.e110 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e110]
      · change |RootAlgebraicIntervals.e114 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e114]
      · change |RootAlgebraicIntervals.e117 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e117]
      · change |RootAlgebraicIntervals.e119 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e119]
      · change |RootAlgebraicIntervals.e120 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e120]
    · fin_cases j
      · change |RootAlgebraicIntervals.e111 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e111]
      · change |RootAlgebraicIntervals.e115 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e115]
      · change |RootAlgebraicIntervals.e118 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e118]
      · change |RootAlgebraicIntervals.e120 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e120]
      · change |RootAlgebraicIntervals.e121 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e121]
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e164 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e164]
      · change |RootAlgebraicIntervals.e165 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e165]
      · change |RootAlgebraicIntervals.e166 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e166]
      · change |RootAlgebraicIntervals.e167 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e167]
      · change |RootAlgebraicIntervals.e168 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e168]
    · fin_cases j
      · change |RootAlgebraicIntervals.e165 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e165]
      · change |RootAlgebraicIntervals.e169 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e169]
      · change |RootAlgebraicIntervals.e170 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e170]
      · change |RootAlgebraicIntervals.e171 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e171]
      · change |RootAlgebraicIntervals.e172 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e172]
    · fin_cases j
      · change |RootAlgebraicIntervals.e166 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e166]
      · change |RootAlgebraicIntervals.e170 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e170]
      · change |RootAlgebraicIntervals.e173 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e173]
      · change |RootAlgebraicIntervals.e174 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e174]
      · change |RootAlgebraicIntervals.e175 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e175]
    · fin_cases j
      · change |RootAlgebraicIntervals.e167 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e167]
      · change |RootAlgebraicIntervals.e171 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e171]
      · change |RootAlgebraicIntervals.e174 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e174]
      · change |RootAlgebraicIntervals.e176 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e176]
      · change |RootAlgebraicIntervals.e177 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e177]
    · fin_cases j
      · change |RootAlgebraicIntervals.e168 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e168]
      · change |RootAlgebraicIntervals.e172 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e172]
      · change |RootAlgebraicIntervals.e175 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e175]
      · change |RootAlgebraicIntervals.e177 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e177]
      · change |RootAlgebraicIntervals.e178 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e178]
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e219 q|≤2
        have h := RootAlgebraicIntervals.h219 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e238 q|≤2
        have h := RootAlgebraicIntervals.h238 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e239 q|≤2
        have h := RootAlgebraicIntervals.h239 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e240 q|≤2
        have h := RootAlgebraicIntervals.h240 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e220 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e220]
    · fin_cases j
      · change |RootAlgebraicIntervals.e241 q|≤2
        have h := RootAlgebraicIntervals.h241 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e243 q|≤2
        have h := RootAlgebraicIntervals.h243 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e244 q|≤2
        have h := RootResponseIntervals.h244 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e245 q|≤2
        have h := RootResponseIntervals.h245 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e242 q|≤2
        have h := RootResponseIntervals.h242 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e246 q|≤2
        have h := RootAlgebraicIntervals.h246 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e248 q|≤2
        have h := RootResponseIntervals.h248 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e249 q|≤2
        have h := RootAlgebraicIntervals.h249 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e250 q|≤2
        have h := RootResponseIntervals.h250 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e247 q|≤2
        have h := RootResponseIntervals.h247 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e251 q|≤2
        have h := RootAlgebraicIntervals.h251 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e253 q|≤2
        have h := RootResponseIntervals.h253 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e254 q|≤2
        have h := RootResponseIntervals.h254 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e255 q|≤2
        have h := RootAlgebraicIntervals.h255 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e252 q|≤2
        have h := RootResponseIntervals.h252 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e220 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e220]
      · change |RootAlgebraicIntervals.e256 q|≤2
        have h := RootResponseIntervals.h256 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e257 q|≤2
        have h := RootResponseIntervals.h257 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e258 q|≤2
        have h := RootResponseIntervals.h258 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e221 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e221]
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e359 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e359]
      · change |RootAlgebraicIntervals.e360 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e360]
      · change |RootAlgebraicIntervals.e361 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e361]
      · change |RootAlgebraicIntervals.e362 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e362]
      · change |RootAlgebraicIntervals.e363 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e363]
    · fin_cases j
      · change |RootAlgebraicIntervals.e360 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e360]
      · change |RootAlgebraicIntervals.e364 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e364]
      · change |RootAlgebraicIntervals.e365 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e365]
      · change |RootAlgebraicIntervals.e366 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e366]
      · change |RootAlgebraicIntervals.e367 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e367]
    · fin_cases j
      · change |RootAlgebraicIntervals.e361 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e361]
      · change |RootAlgebraicIntervals.e365 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e365]
      · change |RootAlgebraicIntervals.e368 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e368]
      · change |RootAlgebraicIntervals.e369 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e369]
      · change |RootAlgebraicIntervals.e370 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e370]
    · fin_cases j
      · change |RootAlgebraicIntervals.e362 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e362]
      · change |RootAlgebraicIntervals.e366 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e366]
      · change |RootAlgebraicIntervals.e369 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e369]
      · change |RootAlgebraicIntervals.e371 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e371]
      · change |RootAlgebraicIntervals.e372 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e372]
    · fin_cases j
      · change |RootAlgebraicIntervals.e363 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e363]
      · change |RootAlgebraicIntervals.e367 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e367]
      · change |RootAlgebraicIntervals.e370 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e370]
      · change |RootAlgebraicIntervals.e372 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e372]
      · change |RootAlgebraicIntervals.e373 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e373]

theorem sin_vertex_column_bound (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) (i : Fin 5) : |sinMatrix q v i 0|≤1 := by
  fin_cases v
  · fin_cases i
    · change |RootAlgebraicIntervals.e107 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e107]
    · change |RootAlgebraicIntervals.e108 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e108]
    · change |RootAlgebraicIntervals.e109 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e109]
    · change |RootAlgebraicIntervals.e110 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e110]
    · change |RootAlgebraicIntervals.e111 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e111]
  · fin_cases i
    · change |RootAlgebraicIntervals.e164 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e164]
    · change |RootAlgebraicIntervals.e165 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e165]
    · change |RootAlgebraicIntervals.e166 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e166]
    · change |RootAlgebraicIntervals.e167 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e167]
    · change |RootAlgebraicIntervals.e168 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e168]
  · fin_cases i
    · change |RootAlgebraicIntervals.e219 q|≤1
      have h := RootAlgebraicIntervals.h219 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e241 q|≤1
      have h := RootAlgebraicIntervals.h241 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e246 q|≤1
      have h := RootAlgebraicIntervals.h246 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e251 q|≤1
      have h := RootAlgebraicIntervals.h251 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e220 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e220]
  · fin_cases i
    · change |RootAlgebraicIntervals.e359 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e359]
    · change |RootAlgebraicIntervals.e360 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e360]
    · change |RootAlgebraicIntervals.e361 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e361]
    · change |RootAlgebraicIntervals.e362 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e362]
    · change |RootAlgebraicIntervals.e363 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e363]

theorem sin_vertex_row_bound (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) (j : Fin 5) : |sinMatrix q v 0 j|≤1 := by
  fin_cases v
  · fin_cases j
    · change |RootAlgebraicIntervals.e107 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e107]
    · change |RootAlgebraicIntervals.e108 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e108]
    · change |RootAlgebraicIntervals.e109 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e109]
    · change |RootAlgebraicIntervals.e110 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e110]
    · change |RootAlgebraicIntervals.e111 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e111]
  · fin_cases j
    · change |RootAlgebraicIntervals.e164 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e164]
    · change |RootAlgebraicIntervals.e165 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e165]
    · change |RootAlgebraicIntervals.e166 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e166]
    · change |RootAlgebraicIntervals.e167 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e167]
    · change |RootAlgebraicIntervals.e168 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e168]
  · fin_cases j
    · change |RootAlgebraicIntervals.e219 q|≤1
      have h := RootAlgebraicIntervals.h219 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e238 q|≤1
      have h := RootAlgebraicIntervals.h238 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e239 q|≤1
      have h := RootAlgebraicIntervals.h239 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e240 q|≤1
      have h := RootAlgebraicIntervals.h240 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e220 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e220]
  · fin_cases j
    · change |RootAlgebraicIntervals.e359 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e359]
    · change |RootAlgebraicIntervals.e360 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e360]
    · change |RootAlgebraicIntervals.e361 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e361]
    · change |RootAlgebraicIntervals.e362 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e362]
    · change |RootAlgebraicIntervals.e363 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e363]

end KuramotoCore.QuarterKernel.RootResponseBounds0
#print axioms KuramotoCore.QuarterKernel.RootResponseBounds0.cos_vertex_entry_bound
#print axioms KuramotoCore.QuarterKernel.RootResponseBounds0.cos_vertex_column_bound
#print axioms KuramotoCore.QuarterKernel.RootResponseBounds0.cos_vertex_row_bound
#print axioms KuramotoCore.QuarterKernel.RootResponseBounds0.sin_vertex_entry_bound
#print axioms KuramotoCore.QuarterKernel.RootResponseBounds0.sin_vertex_column_bound
#print axioms KuramotoCore.QuarterKernel.RootResponseBounds0.sin_vertex_row_bound
