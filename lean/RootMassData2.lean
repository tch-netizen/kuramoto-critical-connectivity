import RootAlgebraicIntervals
import QuarterMatrixPositive
import QuarterGlobalCertificate

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass2
open RootAlgebraicIntervals

noncomputable def massVertices (q : ℝ) : Fin 4→Fin 4→ℝ := ![![(e55 q),(e63 q),(e63 q),(e63 q)],![(e1661 q),(e1661 q),(e63 q),(e63 q)],![(e71 q),(e71 q),(e75 q),(e71 q)],![(e79 q),(e79 q),(e79 q),(e79 q)]]
noncomputable def upperVertices (q : ℝ) : Fin 4→Fin 4→ℝ := ![![(e63 q),(e63 q),(e63 q),(e63 q)],![(e63 q),(e63 q),(e63 q),(e63 q)],![(e71 q),(e75 q),(e71 q),(e75 q)],![(e79 q),(e79 q),(e79 q),(e79 q)]]
noncomputable def beta (q : ℝ) : Fin 4→Fin 4→ℝ := ![![(e3046 q),(e3047 q),(e3048 q),(e3049 q)],![(e3101 q),(e3102 q),(e3103 q),(e3104 q)],![(e3205 q),(e3208 q),(e3214 q),(e3217 q)],![(e3266 q),(e3267 q),(e3268 q),(e3269 q)]]
noncomputable def gamma (q : ℝ) : Fin 4→Fin 4→ℝ := ![![(e3050 q),(e3051 q),(e3052 q),(e3051 q)],![(e3105 q),(e3106 q),(e3107 q),(e3108 q)],![(e2 q),(e3198 q),(e3199 q),(e3200 q)],![(e3270 q),(e3271 q),(e3272 q),(e3273 q)]]
noncomputable def cov (q : ℝ) : Fin 4→Fin 4→Fin 2→Fin 2→ℝ := ![![![![(e3004 q),(e3005 q)],![(e3005 q),(e3006 q)]],![![(e3007 q),(e3008 q)],![(e3008 q),(e3009 q)]],![![(e3010 q),(e3011 q)],![(e3011 q),(e3012 q)]],![![(e3013 q),(e3014 q)],![(e3014 q),(e3015 q)]]],![![![(e3059 q),(e3060 q)],![(e3060 q),(e3061 q)]],![![(e3062 q),(e3063 q)],![(e3063 q),(e3064 q)]],![![(e3065 q),(e3066 q)],![(e3066 q),(e3067 q)]],![![(e3068 q),(e3069 q)],![(e3069 q),(e3070 q)]]],![![![(e3165 q),(e3164 q)],![(e3164 q),(e3167 q)]],![![(e3175 q),(e3174 q)],![(e3174 q),(e3176 q)]],![![(e3185 q),(e3184 q)],![(e3184 q),(e3186 q)]],![![(e3195 q),(e3194 q)],![(e3194 q),(e3197 q)]]],![![![(e3224 q),(e3225 q)],![(e3225 q),(e3226 q)]],![![(e3227 q),(e3228 q)],![(e3228 q),(e3229 q)]],![![(e3230 q),(e3231 q)],![(e3231 q),(e3232 q)]],![![(e3233 q),(e3234 q)],![(e3234 q),(e3235 q)]]]]
noncomputable def cosMatrix (q : ℝ) : Fin 4→Fin 5→Fin 5→ℝ := ![![![(e3016 q),(e3017 q),(e3018 q),(e3019 q),(e3020 q)],![(e3017 q),(e3021 q),(e3022 q),(e3023 q),(e3024 q)],![(e3018 q),(e3022 q),(e3025 q),(e3026 q),(e3027 q)],![(e3019 q),(e3023 q),(e3026 q),(e3028 q),(e3029 q)],![(e3020 q),(e3024 q),(e3027 q),(e3029 q),(e3030 q)]],![![(e3071 q),(e3072 q),(e3073 q),(e3074 q),(e3075 q)],![(e3072 q),(e3076 q),(e3077 q),(e3078 q),(e3079 q)],![(e3073 q),(e3077 q),(e3080 q),(e3081 q),(e3082 q)],![(e3074 q),(e3078 q),(e3081 q),(e3083 q),(e3084 q)],![(e3075 q),(e3079 q),(e3082 q),(e3084 q),(e3085 q)]],![![(e219 q),(e3135 q),(e240 q),(e3121 q),(e238 q)],![(e3136 q),(e3138 q),(e3139 q),(e3137 q),(e3140 q)],![(e251 q),(e3142 q),(e255 q),(e3141 q),(e253 q)],![(e3121 q),(e3143 q),(e3144 q),(e3122 q),(e3145 q)],![(e241 q),(e3147 q),(e245 q),(e3146 q),(e243 q)]],![![(e3236 q),(e3237 q),(e3238 q),(e3239 q),(e3240 q)],![(e3237 q),(e3241 q),(e3242 q),(e3243 q),(e3244 q)],![(e3238 q),(e3242 q),(e3245 q),(e3246 q),(e3247 q)],![(e3239 q),(e3243 q),(e3246 q),(e3248 q),(e3249 q)],![(e3240 q),(e3244 q),(e3247 q),(e3249 q),(e3250 q)]]]
noncomputable def sinMatrix (q : ℝ) : Fin 4→Fin 5→Fin 5→ℝ := ![![![(e3031 q),(e3032 q),(e3033 q),(e3034 q),(e3035 q)],![(e3032 q),(e3036 q),(e3037 q),(e3038 q),(e3039 q)],![(e3033 q),(e3037 q),(e3040 q),(e3041 q),(e3042 q)],![(e3034 q),(e3038 q),(e3041 q),(e3043 q),(e3044 q)],![(e3035 q),(e3039 q),(e3042 q),(e3044 q),(e3045 q)]],![![(e3086 q),(e3087 q),(e3088 q),(e3089 q),(e3090 q)],![(e3087 q),(e3091 q),(e3092 q),(e3093 q),(e3094 q)],![(e3088 q),(e3092 q),(e3095 q),(e3096 q),(e3097 q)],![(e3089 q),(e3093 q),(e3096 q),(e3098 q),(e3099 q)],![(e3090 q),(e3094 q),(e3097 q),(e3099 q),(e3100 q)]],![![(e208 q),(e3148 q),(e3149 q),(e3129 q),(e3149 q)],![(e3150 q),(e3152 q),(e3153 q),(e3151 q),(e3153 q)],![(e3154 q),(e3156 q),(e3157 q),(e3155 q),(e3157 q)],![(e3129 q),(e3158 q),(e3159 q),(e3130 q),(e3159 q)],![(e3154 q),(e3156 q),(e3157 q),(e3155 q),(e3157 q)]],![![(e3251 q),(e3252 q),(e3253 q),(e3254 q),(e3255 q)],![(e3252 q),(e3256 q),(e3257 q),(e3258 q),(e3259 q)],![(e3253 q),(e3257 q),(e3260 q),(e3261 q),(e3262 q)],![(e3254 q),(e3258 q),(e3261 q),(e3263 q),(e3264 q)],![(e3255 q),(e3259 q),(e3262 q),(e3264 q),(e3265 q)]]]
noncomputable def massCoefficients (q : ℝ) : Fin 4→Fin 4→Fin 4→ℝ := ![![![(e3053 q),(e3004 q),(e2 q),(e3015 q)],![(e3006 q),(e3054 q),(e3007 q),(e2 q)],![(e2 q),(e3009 q),(e3055 q),(e3010 q)],![(e3013 q),(e2 q),(e3012 q),(e3056 q)]],![![(e3109 q),(e3059 q),(e2 q),(e3070 q)],![(e3061 q),(e3110 q),(e3062 q),(e2 q)],![(e2 q),(e3064 q),(e3111 q),(e3065 q)],![(e3068 q),(e2 q),(e3067 q),(e3112 q)]],![![(e3218 q),(e3165 q),(e2 q),(e3197 q)],![(e3167 q),(e3219 q),(e3175 q),(e2 q)],![(e2 q),(e3176 q),(e3220 q),(e3185 q)],![(e3195 q),(e2 q),(e3186 q),(e3221 q)]],![![(e3274 q),(e3224 q),(e2 q),(e3235 q)],![(e3226 q),(e3275 q),(e3227 q),(e2 q)],![(e2 q),(e3229 q),(e3276 q),(e3230 q)],![(e3233 q),(e2 q),(e3232 q),(e3277 q)]]]
noncomputable def scales (q : ℝ) : Fin 4→ℝ := ![(e3057 q),(e3113 q),(e3222 q),(e3278 q)]
noncomputable def coefficientValues (q : ℝ) : Fin 4→Fin 4→Fin 4→ℝ := ![![![(e3303 q),(e3582 q),(e3855 q),(e4166 q)],![(e3325 q),(e3603 q),(e3878 q),(e4183 q)],![(e3361 q),(e3638 q),(e3917 q),(e4216 q)],![(e3392 q),(e3670 q),(e3955 q),(e4246 q)]],![![(e3338 q),(e3616 q),(e3890 q),(e4195 q)],![(e3426 q),(e3703 q),(e3987 q),(e4274 q)],![(e3448 q),(e3724 q),(e4013 q),(e4295 q)],![(e3478 q),(e3753 q),(e4045 q),(e4320 q)]],![![(e3372 q),(e3651 q),(e3929 q),(e4228 q)],![(e3458 q),(e3734 q),(e4019 q),(e4301 q)],![(e3510 q),(e3785 q),(e4078 q),(e4348 q)],![(e3527 q),(e3803 q),(e4103 q),(e4366 q)]],![![(e3405 q),(e3683 q),(e3967 q),(e4258 q)],![(e3489 q),(e3763 q),(e4051 q),(e4326 q)],![(e3540 q),(e3815 q),(e4116 q),(e4378 q)],![(e3560 q),(e3834 q),(e4142 q),(e4397 q)]]]
noncomputable def profileCoefficients (q : ℝ) : Fin 4→Fin 10→ℝ := ![![(e3303 q),(e3339 q),(e3373 q),(e3406 q),(e3426 q),(e3459 q),(e3490 q),(e3510 q),(e3541 q),(e3560 q)],![(e3582 q),(e3617 q),(e3652 q),(e3684 q),(e3703 q),(e3735 q),(e3764 q),(e3785 q),(e3816 q),(e3834 q)],![(e3855 q),(e3891 q),(e3930 q),(e3968 q),(e3987 q),(e4020 q),(e4052 q),(e4078 q),(e4117 q),(e4142 q)],![(e4166 q),(e4196 q),(e4229 q),(e4259 q),(e4274 q),(e4302 q),(e4327 q),(e4348 q),(e4379 q),(e4397 q)]]
noncomputable def flowCoefficients (q : ℝ) : Fin 4→Fin 10→ℝ := ![![(e400 q),(e1897 q),(e413 q),(e421 q),(e1901 q),(e1909 q),(e1917 q),(e432 q),(e440 q),(e444 q)],![(e446 q),(e1919 q),(e472 q),(e456 q),(e1920 q),(e3282 q),(e1924 q),(e477 q),(e480 q),(e444 q)],![(e446 q),(e1926 q),(e3285 q),(e456 q),(e1927 q),(e3286 q),(e1929 q),(e492 q),(e495 q),(e444 q)],![(e481 q),(e1932 q),(e3288 q),(e488 q),(e1933 q),(e3290 q),(e1938 q),(e432 q),(e440 q),(e444 q)]]
noncomputable def responseBasis (q : ℝ) : Fin 2→Fin 5→Fin 2→ℝ := ![![![(e1 q),(e2 q)],![(e3120 q),(e2 q)],![(e218 q),(e2 q)],![(e2 q),(e1 q)],![(e215 q),(e2 q)]],![![(e1 q),(e2 q)],![(e3128 q),(e2 q)],![(e196 q),(e2 q)],![(e2 q),(e1 q)],![(e196 q),(e2 q)]]]
noncomputable def responseParameters (q : ℝ) : Fin 2→Fin 2→Fin 2→ℝ := ![![![(e219 q),(e3121 q)],![(e3121 q),(e3122 q)]],![![(e208 q),(e3129 q)],![(e3129 q),(e3130 q)]]]
noncomputable def remainderPositive (q : ℝ) : Fin 4→Fin 4→Fin 4→ℝ := ![![![(e3314 q),(e3348 q),(e3379 q),(e3415 q)],![0,(e3435 q),(e3465 q),(e3499 q)],![0,0,(e2 q),(e3547 q)],![0,0,0,(e3569 q)]],![![(e3593 q),(e3626 q),(e3658 q),(e3693 q)],![0,(e3712 q),(e3741 q),(e3773 q)],![0,0,(e2 q),(e3822 q)],![0,0,0,(e3843 q)]],![![(e3872 q),(e3904 q),(e3943 q),(e3981 q)],![0,(e4000 q),(e4033 q),(e4065 q)],![0,0,(e4091 q),(e4130 q)],![0,0,0,(e4155 q)]],![![(e4177 q),(e4205 q),(e4235 q),(e4268 q)],![0,(e4283 q),(e4308 q),(e4336 q)],![0,0,(e2 q),(e4385 q)],![0,0,0,(e4406 q)]]]
noncomputable def eta : Fin 4→Fin 4→ℝ := ![![0,(213327/10000000),(154498521/10000000),0],![0,(63/5000000),(19/2000000),0],![(71/10000000),(1/125000),(19/2500000),(69/10000000)],![0,(119/10000000),(29/2500000),0]]
noncomputable def remainderGram : Fin 4→Fin 4→Fin 4→ℝ := ![![![0,(33/625000),(-1/5000000),(-13/2500000)],![0,0,(8831/625000),(-3189/2500000)],![0,0,0,0],![0,0,(347/1250000),(129859/2000000)]],![![0,(401/10000000),(-19/100000),(-3/250000)],![0,0,(1/5000000),(-56653/2000000)],![0,0,0,0],![0,(157/2000000),(243/2500000),(209/10000000)]],![![(131/10000000),(-4621/2000000),(107731/10000000),(-171873/500000)],![0,(-245571/5000000),(-20479/10000000),(77759/5000000)],![0,(-8259/10000000),(457541/5000000),(51247/1250000)],![(1949/10000000),(149/1000000),(-1793/2500000),(115467/5000000)]],![![0,(107/2500000),(-197/1000000),(159/5000000)],![0,0,0,(-315737/2000000)],![0,0,0,0],![0,(207/2500000),(1019/10000000),(-39/5000000)]]]
noncomputable def lowerVertices (q : ℝ) (v i : Fin 4) : ℝ := (e34 q-massVertices q v i)/2

theorem massCoefficients_eq (q : ℝ) (v : Fin 4) :
    massCoefficients q v=matrixH (cov q v) (cosMatrix q v) (sinMatrix q v) := by
  funext i j
  fin_cases v <;> fin_cases i <;> fin_cases j
  · change e3053 q=e3021 q+e3036 q
    norm_num only [e3053,e3021,e3036]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e3054 q=e3025 q+e3040 q
    norm_num only [e3054,e3025,e3040]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e3055 q=e3028 q+e3043 q
    norm_num only [e3055,e3028,e3043]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e3056 q=e3030 q+e3045 q
    norm_num only [e3056,e3030,e3045]
  · change e3109 q=e3076 q+e3091 q
    norm_num only [e3109,e3076,e3091]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e3110 q=e3080 q+e3095 q
    norm_num only [e3110,e3080,e3095]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e3111 q=e3083 q+e3098 q
    norm_num only [e3111,e3083,e3098]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e3112 q=e3085 q+e3100 q
    norm_num only [e3112,e3085,e3100]
  · change e3218 q=e3138 q+e3152 q
    norm_num only [e3218,e3138,e3152]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e3219 q=e255 q+e3157 q
    norm_num only [e3219,e255,e3157]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e3220 q=e3122 q+e3130 q
    norm_num only [e3220,e3122,e3130]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e3221 q=e243 q+e3157 q
    norm_num only [e3221,e243,e3157]
  · change e3274 q=e3241 q+e3256 q
    norm_num only [e3274,e3241,e3256]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e3275 q=e3245 q+e3260 q
    norm_num only [e3275,e3245,e3260]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e3276 q=e3248 q+e3263 q
    norm_num only [e3276,e3248,e3263]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e3277 q=e3250 q+e3265 q
    norm_num only [e3277,e3250,e3265]

theorem scales_eq (q : ℝ) (v : Fin 4) :
    scales q v=cosMatrix q v 0 0+sinMatrix q v 0 0 := by
  fin_cases v <;> norm_num [scales,cosMatrix,sinMatrix,
    e3057,e3113,e3222,e3278,e3016,e3017,e3018,e3019,e3020,e3021,e3022,e3023,e3024,e3025,e3026,e3027,e3028,e3029,e3030,e3031,e3032,e3033,e3034,e3035,e3036,e3037,e3038,e3039,e3040,e3041,e3042,e3043,e3044,e3045,e3071,e3072,e3073,e3074,e3075,e3076,e3077,e3078,e3079,e3080,e3081,e3082,e3083,e3084,e3085,e3086,e3087,e3088,e3089,e3090,e3091,e3092,e3093,e3094,e3095,e3096,e3097,e3098,e3099,e3100,e3121,e3122,e3129,e3130,e3236,e3237,e3238,e3239,e3240,e3241,e3242,e3243,e3244,e3245,e3246,e3247,e3248,e3249,e3250,e3251,e3252,e3253,e3254,e3255,e3256,e3257,e3258,e3259,e3260,e3261,e3262,e3263,e3264,e3265]

theorem gamma_nonneg (q : ℝ) (v i : Fin 4) : 0≤gamma q v i := by
  fin_cases v <;> fin_cases i <;> norm_num [gamma,e2,e3050,e3051,e3052,e3105,e3106,e3107,e3108,e3198,e3199,e3200,e3270,e3271,e3272,e3273]

theorem eta_nonneg (i e : Fin 4) : 0≤eta i e := by
  fin_cases i <;> fin_cases e <;> norm_num [eta]

theorem beta_nonneg (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v i : Fin 4) :
    0≤beta q v i := by
  fin_cases v <;> fin_cases i
  · norm_num [beta,e3046]
  · norm_num [beta,e3047]
  · norm_num [beta,e3048]
  · norm_num [beta,e3049]
  · norm_num [beta,e3101]
  · norm_num [beta,e3102]
  · norm_num [beta,e3103]
  · norm_num [beta,e3104]
  · exact (s2_critical_beta0 q hq).le
  · exact (s2_critical_beta1 q hq).le
  · exact (s2_critical_beta2 q).le
  · exact (s2_critical_beta3 q hq).le
  · norm_num [beta,e3266]
  · norm_num [beta,e3267]
  · norm_num [beta,e3268]
  · norm_num [beta,e3269]

theorem scales_lower (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) :
    (1/2:ℝ)≤scales q v := by
  fin_cases v
  · norm_num [scales,e3057]
  · norm_num [scales,e3113]
  · have h := s2_v2_scale_half q hq
    change (1/2:ℝ)≤e3222 q
    dsimp only [e3223,e135] at h
    linarith only [h]
  · norm_num [scales,e3278]

theorem remainder_nonneg (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (i v w : Fin 4) :
    0≤remainderPositive q i v w := by
  fin_cases i <;> fin_cases v <;> fin_cases w
  · exact (s2_N0_0_0 q hq).le
  · exact (s2_N0_0_1 q hq).le
  · exact (s2_N0_0_2 q hq).le
  · exact (s2_N0_0_3 q hq).le
  · norm_num [remainderPositive]
  · exact (s2_N0_1_1 q hq).le
  · exact (s2_N0_1_2 q hq).le
  · exact (s2_N0_1_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive,e2]
  · exact (s2_N0_2_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · exact (s2_N0_3_3 q hq).le
  · exact (s2_N1_0_0 q hq).le
  · exact (s2_N1_0_1 q hq).le
  · exact (s2_N1_0_2 q hq).le
  · exact (s2_N1_0_3 q hq).le
  · norm_num [remainderPositive]
  · exact (s2_N1_1_1 q hq).le
  · exact (s2_N1_1_2 q hq).le
  · exact (s2_N1_1_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive,e2]
  · exact (s2_N1_2_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · exact (s2_N1_3_3 q hq).le
  · exact (s2_N2_0_0 q hq).le
  · exact (s2_N2_0_1 q hq).le
  · exact (s2_N2_0_2 q hq).le
  · exact (s2_N2_0_3 q hq).le
  · norm_num [remainderPositive]
  · exact (s2_N2_1_1 q hq).le
  · exact (s2_N2_1_2 q hq).le
  · exact (s2_N2_1_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · exact (s2_N2_2_2 q hq).le
  · exact (s2_N2_2_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · exact (s2_N2_3_3 q hq).le
  · exact (s2_N3_0_0 q hq).le
  · exact (s2_N3_0_1 q hq).le
  · exact (s2_N3_0_2 q hq).le
  · exact (s2_N3_0_3 q hq).le
  · norm_num [remainderPositive]
  · exact (s2_N3_1_1 q hq).le
  · exact (s2_N3_1_2 q hq).le
  · exact (s2_N3_1_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive,e2]
  · exact (s2_N3_2_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · exact (s2_N3_3_3 q hq).le

end KuramotoCore.QuarterKernel.RootMass2

#print axioms KuramotoCore.QuarterKernel.RootMass2.massCoefficients_eq
#print axioms KuramotoCore.QuarterKernel.RootMass2.scales_eq
#print axioms KuramotoCore.QuarterKernel.RootMass2.gamma_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass2.eta_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass2.beta_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass2.scales_lower
#print axioms KuramotoCore.QuarterKernel.RootMass2.remainder_nonneg
