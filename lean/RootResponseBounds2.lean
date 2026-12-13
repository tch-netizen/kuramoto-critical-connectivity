import RootStrayIdentities2
import RootResponseIntervals

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootResponseBounds2
open RootMass2

theorem cos_vertex_entry_bound (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) (i j : Fin 5) : |cosMatrix q v i j|≤2 := by
  fin_cases v
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e3016 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3016]
      · change |RootAlgebraicIntervals.e3017 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3017]
      · change |RootAlgebraicIntervals.e3018 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3018]
      · change |RootAlgebraicIntervals.e3019 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3019]
      · change |RootAlgebraicIntervals.e3020 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3020]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3017 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3017]
      · change |RootAlgebraicIntervals.e3021 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3021]
      · change |RootAlgebraicIntervals.e3022 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3022]
      · change |RootAlgebraicIntervals.e3023 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3023]
      · change |RootAlgebraicIntervals.e3024 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3024]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3018 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3018]
      · change |RootAlgebraicIntervals.e3022 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3022]
      · change |RootAlgebraicIntervals.e3025 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3025]
      · change |RootAlgebraicIntervals.e3026 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3026]
      · change |RootAlgebraicIntervals.e3027 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3027]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3019 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3019]
      · change |RootAlgebraicIntervals.e3023 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3023]
      · change |RootAlgebraicIntervals.e3026 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3026]
      · change |RootAlgebraicIntervals.e3028 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3028]
      · change |RootAlgebraicIntervals.e3029 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3029]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3020 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3020]
      · change |RootAlgebraicIntervals.e3024 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3024]
      · change |RootAlgebraicIntervals.e3027 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3027]
      · change |RootAlgebraicIntervals.e3029 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3029]
      · change |RootAlgebraicIntervals.e3030 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3030]
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e3071 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3071]
      · change |RootAlgebraicIntervals.e3072 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3072]
      · change |RootAlgebraicIntervals.e3073 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3073]
      · change |RootAlgebraicIntervals.e3074 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3074]
      · change |RootAlgebraicIntervals.e3075 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3075]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3072 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3072]
      · change |RootAlgebraicIntervals.e3076 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3076]
      · change |RootAlgebraicIntervals.e3077 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3077]
      · change |RootAlgebraicIntervals.e3078 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3078]
      · change |RootAlgebraicIntervals.e3079 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3079]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3073 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3073]
      · change |RootAlgebraicIntervals.e3077 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3077]
      · change |RootAlgebraicIntervals.e3080 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3080]
      · change |RootAlgebraicIntervals.e3081 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3081]
      · change |RootAlgebraicIntervals.e3082 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3082]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3074 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3074]
      · change |RootAlgebraicIntervals.e3078 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3078]
      · change |RootAlgebraicIntervals.e3081 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3081]
      · change |RootAlgebraicIntervals.e3083 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3083]
      · change |RootAlgebraicIntervals.e3084 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3084]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3075 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3075]
      · change |RootAlgebraicIntervals.e3079 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3079]
      · change |RootAlgebraicIntervals.e3082 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3082]
      · change |RootAlgebraicIntervals.e3084 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3084]
      · change |RootAlgebraicIntervals.e3085 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3085]
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e219 q|≤2
        have h := RootAlgebraicIntervals.h219 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3135 q|≤2
        have h := RootAlgebraicIntervals.h3135 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e240 q|≤2
        have h := RootAlgebraicIntervals.h240 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3121 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3121]
      · change |RootAlgebraicIntervals.e238 q|≤2
        have h := RootAlgebraicIntervals.h238 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3136 q|≤2
        have h := RootAlgebraicIntervals.h3136 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3138 q|≤2
        have h := RootAlgebraicIntervals.h3138 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3139 q|≤2
        have h := RootResponseIntervals.h3139 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3137 q|≤2
        have h := RootResponseIntervals.h3137 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3140 q|≤2
        have h := RootResponseIntervals.h3140 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e251 q|≤2
        have h := RootAlgebraicIntervals.h251 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3142 q|≤2
        have h := RootResponseIntervals.h3142 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e255 q|≤2
        have h := RootAlgebraicIntervals.h255 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3141 q|≤2
        have h := RootResponseIntervals.h3141 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e253 q|≤2
        have h := RootResponseIntervals.h253 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3121 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3121]
      · change |RootAlgebraicIntervals.e3143 q|≤2
        have h := RootResponseIntervals.h3143 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3144 q|≤2
        have h := RootResponseIntervals.h3144 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3122 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3122]
      · change |RootAlgebraicIntervals.e3145 q|≤2
        have h := RootResponseIntervals.h3145 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e241 q|≤2
        have h := RootAlgebraicIntervals.h241 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3147 q|≤2
        have h := RootResponseIntervals.h3147 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e245 q|≤2
        have h := RootResponseIntervals.h245 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3146 q|≤2
        have h := RootResponseIntervals.h3146 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e243 q|≤2
        have h := RootAlgebraicIntervals.h243 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e3236 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3236]
      · change |RootAlgebraicIntervals.e3237 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3237]
      · change |RootAlgebraicIntervals.e3238 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3238]
      · change |RootAlgebraicIntervals.e3239 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3239]
      · change |RootAlgebraicIntervals.e3240 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3240]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3237 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3237]
      · change |RootAlgebraicIntervals.e3241 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3241]
      · change |RootAlgebraicIntervals.e3242 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3242]
      · change |RootAlgebraicIntervals.e3243 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3243]
      · change |RootAlgebraicIntervals.e3244 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3244]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3238 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3238]
      · change |RootAlgebraicIntervals.e3242 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3242]
      · change |RootAlgebraicIntervals.e3245 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3245]
      · change |RootAlgebraicIntervals.e3246 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3246]
      · change |RootAlgebraicIntervals.e3247 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3247]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3239 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3239]
      · change |RootAlgebraicIntervals.e3243 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3243]
      · change |RootAlgebraicIntervals.e3246 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3246]
      · change |RootAlgebraicIntervals.e3248 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3248]
      · change |RootAlgebraicIntervals.e3249 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3249]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3240 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3240]
      · change |RootAlgebraicIntervals.e3244 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3244]
      · change |RootAlgebraicIntervals.e3247 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3247]
      · change |RootAlgebraicIntervals.e3249 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3249]
      · change |RootAlgebraicIntervals.e3250 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3250]

theorem cos_vertex_column_bound (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) (i : Fin 5) : |cosMatrix q v i 0|≤1 := by
  fin_cases v
  · fin_cases i
    · change |RootAlgebraicIntervals.e3016 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3016]
    · change |RootAlgebraicIntervals.e3017 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3017]
    · change |RootAlgebraicIntervals.e3018 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3018]
    · change |RootAlgebraicIntervals.e3019 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3019]
    · change |RootAlgebraicIntervals.e3020 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3020]
  · fin_cases i
    · change |RootAlgebraicIntervals.e3071 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3071]
    · change |RootAlgebraicIntervals.e3072 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3072]
    · change |RootAlgebraicIntervals.e3073 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3073]
    · change |RootAlgebraicIntervals.e3074 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3074]
    · change |RootAlgebraicIntervals.e3075 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3075]
  · fin_cases i
    · change |RootAlgebraicIntervals.e219 q|≤1
      have h := RootAlgebraicIntervals.h219 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e3136 q|≤1
      have h := RootAlgebraicIntervals.h3136 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e251 q|≤1
      have h := RootAlgebraicIntervals.h251 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e3121 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3121]
    · change |RootAlgebraicIntervals.e241 q|≤1
      have h := RootAlgebraicIntervals.h241 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
  · fin_cases i
    · change |RootAlgebraicIntervals.e3236 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3236]
    · change |RootAlgebraicIntervals.e3237 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3237]
    · change |RootAlgebraicIntervals.e3238 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3238]
    · change |RootAlgebraicIntervals.e3239 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3239]
    · change |RootAlgebraicIntervals.e3240 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3240]

theorem cos_vertex_row_bound (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) (j : Fin 5) : |cosMatrix q v 0 j|≤1 := by
  fin_cases v
  · fin_cases j
    · change |RootAlgebraicIntervals.e3016 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3016]
    · change |RootAlgebraicIntervals.e3017 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3017]
    · change |RootAlgebraicIntervals.e3018 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3018]
    · change |RootAlgebraicIntervals.e3019 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3019]
    · change |RootAlgebraicIntervals.e3020 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3020]
  · fin_cases j
    · change |RootAlgebraicIntervals.e3071 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3071]
    · change |RootAlgebraicIntervals.e3072 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3072]
    · change |RootAlgebraicIntervals.e3073 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3073]
    · change |RootAlgebraicIntervals.e3074 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3074]
    · change |RootAlgebraicIntervals.e3075 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3075]
  · fin_cases j
    · change |RootAlgebraicIntervals.e219 q|≤1
      have h := RootAlgebraicIntervals.h219 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e3135 q|≤1
      have h := RootAlgebraicIntervals.h3135 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e240 q|≤1
      have h := RootAlgebraicIntervals.h240 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e3121 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3121]
    · change |RootAlgebraicIntervals.e238 q|≤1
      have h := RootAlgebraicIntervals.h238 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
  · fin_cases j
    · change |RootAlgebraicIntervals.e3236 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3236]
    · change |RootAlgebraicIntervals.e3237 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3237]
    · change |RootAlgebraicIntervals.e3238 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3238]
    · change |RootAlgebraicIntervals.e3239 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3239]
    · change |RootAlgebraicIntervals.e3240 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3240]

theorem sin_vertex_entry_bound (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) (i j : Fin 5) : |sinMatrix q v i j|≤2 := by
  fin_cases v
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e3031 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3031]
      · change |RootAlgebraicIntervals.e3032 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3032]
      · change |RootAlgebraicIntervals.e3033 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3033]
      · change |RootAlgebraicIntervals.e3034 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3034]
      · change |RootAlgebraicIntervals.e3035 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3035]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3032 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3032]
      · change |RootAlgebraicIntervals.e3036 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3036]
      · change |RootAlgebraicIntervals.e3037 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3037]
      · change |RootAlgebraicIntervals.e3038 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3038]
      · change |RootAlgebraicIntervals.e3039 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3039]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3033 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3033]
      · change |RootAlgebraicIntervals.e3037 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3037]
      · change |RootAlgebraicIntervals.e3040 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3040]
      · change |RootAlgebraicIntervals.e3041 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3041]
      · change |RootAlgebraicIntervals.e3042 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3042]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3034 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3034]
      · change |RootAlgebraicIntervals.e3038 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3038]
      · change |RootAlgebraicIntervals.e3041 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3041]
      · change |RootAlgebraicIntervals.e3043 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3043]
      · change |RootAlgebraicIntervals.e3044 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3044]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3035 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3035]
      · change |RootAlgebraicIntervals.e3039 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3039]
      · change |RootAlgebraicIntervals.e3042 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3042]
      · change |RootAlgebraicIntervals.e3044 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3044]
      · change |RootAlgebraicIntervals.e3045 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3045]
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e3086 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3086]
      · change |RootAlgebraicIntervals.e3087 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3087]
      · change |RootAlgebraicIntervals.e3088 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3088]
      · change |RootAlgebraicIntervals.e3089 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3089]
      · change |RootAlgebraicIntervals.e3090 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3090]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3087 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3087]
      · change |RootAlgebraicIntervals.e3091 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3091]
      · change |RootAlgebraicIntervals.e3092 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3092]
      · change |RootAlgebraicIntervals.e3093 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3093]
      · change |RootAlgebraicIntervals.e3094 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3094]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3088 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3088]
      · change |RootAlgebraicIntervals.e3092 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3092]
      · change |RootAlgebraicIntervals.e3095 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3095]
      · change |RootAlgebraicIntervals.e3096 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3096]
      · change |RootAlgebraicIntervals.e3097 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3097]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3089 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3089]
      · change |RootAlgebraicIntervals.e3093 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3093]
      · change |RootAlgebraicIntervals.e3096 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3096]
      · change |RootAlgebraicIntervals.e3098 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3098]
      · change |RootAlgebraicIntervals.e3099 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3099]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3090 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3090]
      · change |RootAlgebraicIntervals.e3094 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3094]
      · change |RootAlgebraicIntervals.e3097 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3097]
      · change |RootAlgebraicIntervals.e3099 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3099]
      · change |RootAlgebraicIntervals.e3100 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3100]
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e208 q|≤2
        have h := RootAlgebraicIntervals.h208 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3148 q|≤2
        have h := RootAlgebraicIntervals.h3148 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3149 q|≤2
        have h := RootAlgebraicIntervals.h3149 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3129 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3129]
      · change |RootAlgebraicIntervals.e3149 q|≤2
        have h := RootAlgebraicIntervals.h3149 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3150 q|≤2
        have h := RootAlgebraicIntervals.h3150 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3152 q|≤2
        have h := RootAlgebraicIntervals.h3152 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3153 q|≤2
        have h := RootResponseIntervals.h3153 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3151 q|≤2
        have h := RootResponseIntervals.h3151 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3153 q|≤2
        have h := RootResponseIntervals.h3153 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3154 q|≤2
        have h := RootAlgebraicIntervals.h3154 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3156 q|≤2
        have h := RootResponseIntervals.h3156 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3157 q|≤2
        have h := RootAlgebraicIntervals.h3157 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3155 q|≤2
        have h := RootResponseIntervals.h3155 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3157 q|≤2
        have h := RootAlgebraicIntervals.h3157 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3129 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3129]
      · change |RootAlgebraicIntervals.e3158 q|≤2
        have h := RootResponseIntervals.h3158 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3159 q|≤2
        have h := RootResponseIntervals.h3159 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3130 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3130]
      · change |RootAlgebraicIntervals.e3159 q|≤2
        have h := RootResponseIntervals.h3159 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3154 q|≤2
        have h := RootAlgebraicIntervals.h3154 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3156 q|≤2
        have h := RootResponseIntervals.h3156 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3157 q|≤2
        have h := RootAlgebraicIntervals.h3157 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3155 q|≤2
        have h := RootResponseIntervals.h3155 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e3157 q|≤2
        have h := RootAlgebraicIntervals.h3157 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e3251 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3251]
      · change |RootAlgebraicIntervals.e3252 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3252]
      · change |RootAlgebraicIntervals.e3253 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3253]
      · change |RootAlgebraicIntervals.e3254 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3254]
      · change |RootAlgebraicIntervals.e3255 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3255]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3252 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3252]
      · change |RootAlgebraicIntervals.e3256 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3256]
      · change |RootAlgebraicIntervals.e3257 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3257]
      · change |RootAlgebraicIntervals.e3258 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3258]
      · change |RootAlgebraicIntervals.e3259 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3259]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3253 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3253]
      · change |RootAlgebraicIntervals.e3257 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3257]
      · change |RootAlgebraicIntervals.e3260 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3260]
      · change |RootAlgebraicIntervals.e3261 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3261]
      · change |RootAlgebraicIntervals.e3262 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3262]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3254 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3254]
      · change |RootAlgebraicIntervals.e3258 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3258]
      · change |RootAlgebraicIntervals.e3261 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3261]
      · change |RootAlgebraicIntervals.e3263 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3263]
      · change |RootAlgebraicIntervals.e3264 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3264]
    · fin_cases j
      · change |RootAlgebraicIntervals.e3255 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3255]
      · change |RootAlgebraicIntervals.e3259 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3259]
      · change |RootAlgebraicIntervals.e3262 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3262]
      · change |RootAlgebraicIntervals.e3264 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3264]
      · change |RootAlgebraicIntervals.e3265 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e3265]

theorem sin_vertex_column_bound (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) (i : Fin 5) : |sinMatrix q v i 0|≤1 := by
  fin_cases v
  · fin_cases i
    · change |RootAlgebraicIntervals.e3031 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3031]
    · change |RootAlgebraicIntervals.e3032 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3032]
    · change |RootAlgebraicIntervals.e3033 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3033]
    · change |RootAlgebraicIntervals.e3034 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3034]
    · change |RootAlgebraicIntervals.e3035 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3035]
  · fin_cases i
    · change |RootAlgebraicIntervals.e3086 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3086]
    · change |RootAlgebraicIntervals.e3087 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3087]
    · change |RootAlgebraicIntervals.e3088 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3088]
    · change |RootAlgebraicIntervals.e3089 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3089]
    · change |RootAlgebraicIntervals.e3090 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3090]
  · fin_cases i
    · change |RootAlgebraicIntervals.e208 q|≤1
      have h := RootAlgebraicIntervals.h208 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e3150 q|≤1
      have h := RootAlgebraicIntervals.h3150 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e3154 q|≤1
      have h := RootAlgebraicIntervals.h3154 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e3129 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3129]
    · change |RootAlgebraicIntervals.e3154 q|≤1
      have h := RootAlgebraicIntervals.h3154 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
  · fin_cases i
    · change |RootAlgebraicIntervals.e3251 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3251]
    · change |RootAlgebraicIntervals.e3252 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3252]
    · change |RootAlgebraicIntervals.e3253 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3253]
    · change |RootAlgebraicIntervals.e3254 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3254]
    · change |RootAlgebraicIntervals.e3255 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3255]

theorem sin_vertex_row_bound (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) (j : Fin 5) : |sinMatrix q v 0 j|≤1 := by
  fin_cases v
  · fin_cases j
    · change |RootAlgebraicIntervals.e3031 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3031]
    · change |RootAlgebraicIntervals.e3032 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3032]
    · change |RootAlgebraicIntervals.e3033 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3033]
    · change |RootAlgebraicIntervals.e3034 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3034]
    · change |RootAlgebraicIntervals.e3035 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3035]
  · fin_cases j
    · change |RootAlgebraicIntervals.e3086 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3086]
    · change |RootAlgebraicIntervals.e3087 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3087]
    · change |RootAlgebraicIntervals.e3088 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3088]
    · change |RootAlgebraicIntervals.e3089 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3089]
    · change |RootAlgebraicIntervals.e3090 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3090]
  · fin_cases j
    · change |RootAlgebraicIntervals.e208 q|≤1
      have h := RootAlgebraicIntervals.h208 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e3148 q|≤1
      have h := RootAlgebraicIntervals.h3148 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e3149 q|≤1
      have h := RootAlgebraicIntervals.h3149 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e3129 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3129]
    · change |RootAlgebraicIntervals.e3149 q|≤1
      have h := RootAlgebraicIntervals.h3149 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
  · fin_cases j
    · change |RootAlgebraicIntervals.e3251 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3251]
    · change |RootAlgebraicIntervals.e3252 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3252]
    · change |RootAlgebraicIntervals.e3253 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3253]
    · change |RootAlgebraicIntervals.e3254 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3254]
    · change |RootAlgebraicIntervals.e3255 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e3255]

end KuramotoCore.QuarterKernel.RootResponseBounds2
#print axioms KuramotoCore.QuarterKernel.RootResponseBounds2.cos_vertex_entry_bound
#print axioms KuramotoCore.QuarterKernel.RootResponseBounds2.cos_vertex_column_bound
#print axioms KuramotoCore.QuarterKernel.RootResponseBounds2.cos_vertex_row_bound
#print axioms KuramotoCore.QuarterKernel.RootResponseBounds2.sin_vertex_entry_bound
#print axioms KuramotoCore.QuarterKernel.RootResponseBounds2.sin_vertex_column_bound
#print axioms KuramotoCore.QuarterKernel.RootResponseBounds2.sin_vertex_row_bound
