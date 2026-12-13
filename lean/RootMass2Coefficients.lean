import RootMassData2
import RootMassPolynomial

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass2
open RootAlgebraicIntervals

set_option maxHeartbeats 4000000 in
theorem coefficientValues_eq (q : ℝ) (v u i : Fin 4) :
    coefficientValues q v u i=
      linearSlope (fun _ => 0) (beta q v) (gamma q v) (massCoefficients q v)
        (massVertices q u) (lowerVertices q u) (upperVertices q u) i+
          scales q v*massVertices q u i := by
  fin_cases v <;> fin_cases u <;> fin_cases i
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3303 q= -(e3046 q*((e34 q-e55 q)/2))+e3050 q*e63 q+
      (e3053 q*e55 q+(e3004 q*e63 q+(e2 q*e63 q+e3015 q*e63 q)))+e3057 q*e55 q
    dsimp only [e1,e2,e26,e389,e390,e3004,e3015,e3046,e3050,e3053,e3057,e3291,e3292,e3293,e3294,e3295,e3296,e3297,e3298,e3299,e3300,e3301,e3302,e3303]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3582 q= -(e3047 q*((e34 q-e63 q)/2))+e3051 q*e63 q+
      (e3006 q*e55 q+(e3054 q*e63 q+(e3007 q*e63 q+e2 q*e63 q)))+e3057 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3006,e3007,e3047,e3051,e3054,e3057,e3570,e3571,e3572,e3573,e3574,e3575,e3576,e3577,e3578,e3579,e3580,e3581,e3582]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3855 q= -(e3048 q*((e34 q-e63 q)/2))+e3052 q*e63 q+
      (e2 q*e55 q+(e3009 q*e63 q+(e3055 q*e63 q+e3010 q*e63 q)))+e3057 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3009,e3010,e3048,e3052,e3055,e3057,e3581,e3844,e3845,e3846,e3847,e3848,e3849,e3850,e3851,e3852,e3853,e3854,e3855]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4166 q= -(e3049 q*((e34 q-e63 q)/2))+e3051 q*e63 q+
      (e3013 q*e55 q+(e2 q*e63 q+(e3012 q*e63 q+e3056 q*e63 q)))+e3057 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3012,e3013,e3049,e3051,e3056,e3057,e3579,e3581,e4156,e4157,e4158,e4159,e4160,e4161,e4162,e4163,e4164,e4165,e4166]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3325 q= -(e3046 q*((e34 q-e1661 q)/2))+e3050 q*e63 q+
      (e3053 q*e1661 q+(e3004 q*e1661 q+(e2 q*e63 q+e3015 q*e63 q)))+e3057 q*e1661 q
    dsimp only [e1,e2,e26,e1887,e1888,e3004,e3015,e3046,e3050,e3053,e3057,e3294,e3300,e3315,e3316,e3317,e3318,e3319,e3320,e3321,e3322,e3323,e3324,e3325]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3603 q= -(e3047 q*((e34 q-e1661 q)/2))+e3051 q*e63 q+
      (e3006 q*e1661 q+(e3054 q*e1661 q+(e3007 q*e63 q+e2 q*e63 q)))+e3057 q*e1661 q
    dsimp only [e1,e2,e26,e1887,e1888,e3006,e3007,e3047,e3051,e3054,e3057,e3324,e3573,e3579,e3594,e3595,e3596,e3597,e3598,e3599,e3600,e3601,e3602,e3603]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3878 q= -(e3048 q*((e34 q-e63 q)/2))+e3052 q*e63 q+
      (e2 q*e1661 q+(e3009 q*e1661 q+(e3055 q*e63 q+e3010 q*e63 q)))+e3057 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3009,e3010,e3048,e3052,e3055,e3057,e3581,e3845,e3847,e3849,e3850,e3851,e3853,e3873,e3874,e3875,e3876,e3877,e3878]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4183 q= -(e3049 q*((e34 q-e63 q)/2))+e3051 q*e63 q+
      (e3013 q*e1661 q+(e2 q*e1661 q+(e3012 q*e63 q+e3056 q*e63 q)))+e3057 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3012,e3013,e3049,e3051,e3056,e3057,e3579,e3581,e4157,e4159,e4161,e4162,e4163,e4178,e4179,e4180,e4181,e4182,e4183]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3361 q= -(e3046 q*((e34 q-e71 q)/2))+e3050 q*e71 q+
      (e3053 q*e71 q+(e3004 q*e71 q+(e2 q*e75 q+e3015 q*e71 q)))+e3057 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e3004,e3015,e3046,e3050,e3053,e3057,e3349,e3350,e3351,e3352,e3353,e3354,e3355,e3356,e3357,e3358,e3359,e3360,e3361]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3638 q= -(e3047 q*((e34 q-e71 q)/2))+e3051 q*e75 q+
      (e3006 q*e71 q+(e3054 q*e71 q+(e3007 q*e75 q+e2 q*e71 q)))+e3057 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e3006,e3007,e3047,e3051,e3054,e3057,e3360,e3627,e3628,e3629,e3630,e3631,e3632,e3633,e3634,e3635,e3636,e3637,e3638]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3917 q= -(e3048 q*((e34 q-e75 q)/2))+e3052 q*e71 q+
      (e2 q*e71 q+(e3009 q*e71 q+(e3055 q*e75 q+e3010 q*e71 q)))+e3057 q*e75 q
    dsimp only [e1,e2,e26,e1396,e1397,e3009,e3010,e3048,e3052,e3055,e3057,e3905,e3906,e3907,e3908,e3909,e3910,e3911,e3912,e3913,e3914,e3915,e3916,e3917]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4216 q= -(e3049 q*((e34 q-e71 q)/2))+e3051 q*e75 q+
      (e3013 q*e71 q+(e2 q*e71 q+(e3012 q*e75 q+e3056 q*e71 q)))+e3057 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e3012,e3013,e3049,e3051,e3056,e3057,e3360,e3636,e4206,e4207,e4208,e4209,e4210,e4211,e4212,e4213,e4214,e4215,e4216]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3392 q= -(e3046 q*((e34 q-e79 q)/2))+e3050 q*e79 q+
      (e3053 q*e79 q+(e3004 q*e79 q+(e2 q*e79 q+e3015 q*e79 q)))+e3057 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e3004,e3015,e3046,e3050,e3053,e3057,e3380,e3381,e3382,e3383,e3384,e3385,e3386,e3387,e3388,e3389,e3390,e3391,e3392]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3670 q= -(e3047 q*((e34 q-e79 q)/2))+e3051 q*e79 q+
      (e3006 q*e79 q+(e3054 q*e79 q+(e3007 q*e79 q+e2 q*e79 q)))+e3057 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e3006,e3007,e3047,e3051,e3054,e3057,e3391,e3659,e3660,e3661,e3662,e3663,e3664,e3665,e3666,e3667,e3668,e3669,e3670]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3955 q= -(e3048 q*((e34 q-e79 q)/2))+e3052 q*e79 q+
      (e2 q*e79 q+(e3009 q*e79 q+(e3055 q*e79 q+e3010 q*e79 q)))+e3057 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e3009,e3010,e3048,e3052,e3055,e3057,e3391,e3944,e3945,e3946,e3947,e3948,e3949,e3950,e3951,e3952,e3953,e3954,e3955]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4246 q= -(e3049 q*((e34 q-e79 q)/2))+e3051 q*e79 q+
      (e3013 q*e79 q+(e2 q*e79 q+(e3012 q*e79 q+e3056 q*e79 q)))+e3057 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e3012,e3013,e3049,e3051,e3056,e3057,e3391,e3668,e4236,e4237,e4238,e4239,e4240,e4241,e4242,e4243,e4244,e4245,e4246]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3338 q= -(e3101 q*((e34 q-e55 q)/2))+e3105 q*e63 q+
      (e3109 q*e55 q+(e3059 q*e63 q+(e2 q*e63 q+e3070 q*e63 q)))+e3113 q*e55 q
    dsimp only [e1,e2,e26,e389,e390,e3059,e3070,e3101,e3105,e3109,e3113,e3326,e3327,e3328,e3329,e3330,e3331,e3332,e3333,e3334,e3335,e3336,e3337,e3338]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3616 q= -(e3102 q*((e34 q-e63 q)/2))+e3106 q*e63 q+
      (e3061 q*e55 q+(e3110 q*e63 q+(e3062 q*e63 q+e2 q*e63 q)))+e3113 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3061,e3062,e3102,e3106,e3110,e3113,e3604,e3605,e3606,e3607,e3608,e3609,e3610,e3611,e3612,e3613,e3614,e3615,e3616]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3890 q= -(e3103 q*((e34 q-e63 q)/2))+e3107 q*e63 q+
      (e2 q*e55 q+(e3064 q*e63 q+(e3111 q*e63 q+e3065 q*e63 q)))+e3113 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3064,e3065,e3103,e3107,e3111,e3113,e3615,e3879,e3880,e3881,e3882,e3883,e3884,e3885,e3886,e3887,e3888,e3889,e3890]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4195 q= -(e3104 q*((e34 q-e63 q)/2))+e3108 q*e63 q+
      (e3068 q*e55 q+(e2 q*e63 q+(e3067 q*e63 q+e3112 q*e63 q)))+e3113 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3067,e3068,e3104,e3108,e3112,e3113,e3615,e4184,e4185,e4186,e4187,e4188,e4189,e4190,e4191,e4192,e4193,e4194,e4195]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3426 q= -(e3101 q*((e34 q-e1661 q)/2))+e3105 q*e63 q+
      (e3109 q*e1661 q+(e3059 q*e1661 q+(e2 q*e63 q+e3070 q*e63 q)))+e3113 q*e1661 q
    dsimp only [e1,e2,e26,e1887,e1888,e3059,e3070,e3101,e3105,e3109,e3113,e3329,e3335,e3416,e3417,e3418,e3419,e3420,e3421,e3422,e3423,e3424,e3425,e3426]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3703 q= -(e3102 q*((e34 q-e1661 q)/2))+e3106 q*e63 q+
      (e3061 q*e1661 q+(e3110 q*e1661 q+(e3062 q*e63 q+e2 q*e63 q)))+e3113 q*e1661 q
    dsimp only [e1,e2,e26,e1887,e1888,e3061,e3062,e3102,e3106,e3110,e3113,e3425,e3607,e3613,e3694,e3695,e3696,e3697,e3698,e3699,e3700,e3701,e3702,e3703]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3987 q= -(e3103 q*((e34 q-e63 q)/2))+e3107 q*e63 q+
      (e2 q*e1661 q+(e3064 q*e1661 q+(e3111 q*e63 q+e3065 q*e63 q)))+e3113 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3064,e3065,e3103,e3107,e3111,e3113,e3615,e3880,e3882,e3884,e3885,e3886,e3888,e3982,e3983,e3984,e3985,e3986,e3987]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4274 q= -(e3104 q*((e34 q-e63 q)/2))+e3108 q*e63 q+
      (e3068 q*e1661 q+(e2 q*e1661 q+(e3067 q*e63 q+e3112 q*e63 q)))+e3113 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3067,e3068,e3104,e3108,e3112,e3113,e3615,e4185,e4187,e4189,e4190,e4191,e4193,e4269,e4270,e4271,e4272,e4273,e4274]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3448 q= -(e3101 q*((e34 q-e71 q)/2))+e3105 q*e71 q+
      (e3109 q*e71 q+(e3059 q*e71 q+(e2 q*e75 q+e3070 q*e71 q)))+e3113 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e3059,e3070,e3101,e3105,e3109,e3113,e3436,e3437,e3438,e3439,e3440,e3441,e3442,e3443,e3444,e3445,e3446,e3447,e3448]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3724 q= -(e3102 q*((e34 q-e71 q)/2))+e3106 q*e75 q+
      (e3061 q*e71 q+(e3110 q*e71 q+(e3062 q*e75 q+e2 q*e71 q)))+e3113 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e3061,e3062,e3102,e3106,e3110,e3113,e3447,e3713,e3714,e3715,e3716,e3717,e3718,e3719,e3720,e3721,e3722,e3723,e3724]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4013 q= -(e3103 q*((e34 q-e75 q)/2))+e3107 q*e71 q+
      (e2 q*e71 q+(e3064 q*e71 q+(e3111 q*e75 q+e3065 q*e71 q)))+e3113 q*e75 q
    dsimp only [e1,e2,e26,e1396,e1397,e3064,e3065,e3103,e3107,e3111,e3113,e4001,e4002,e4003,e4004,e4005,e4006,e4007,e4008,e4009,e4010,e4011,e4012,e4013]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4295 q= -(e3104 q*((e34 q-e71 q)/2))+e3108 q*e75 q+
      (e3068 q*e71 q+(e2 q*e71 q+(e3067 q*e75 q+e3112 q*e71 q)))+e3113 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e3067,e3068,e3104,e3108,e3112,e3113,e3447,e4284,e4285,e4286,e4287,e4288,e4289,e4290,e4291,e4292,e4293,e4294,e4295]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3478 q= -(e3101 q*((e34 q-e79 q)/2))+e3105 q*e79 q+
      (e3109 q*e79 q+(e3059 q*e79 q+(e2 q*e79 q+e3070 q*e79 q)))+e3113 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e3059,e3070,e3101,e3105,e3109,e3113,e3466,e3467,e3468,e3469,e3470,e3471,e3472,e3473,e3474,e3475,e3476,e3477,e3478]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3753 q= -(e3102 q*((e34 q-e79 q)/2))+e3106 q*e79 q+
      (e3061 q*e79 q+(e3110 q*e79 q+(e3062 q*e79 q+e2 q*e79 q)))+e3113 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e3061,e3062,e3102,e3106,e3110,e3113,e3477,e3742,e3743,e3744,e3745,e3746,e3747,e3748,e3749,e3750,e3751,e3752,e3753]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4045 q= -(e3103 q*((e34 q-e79 q)/2))+e3107 q*e79 q+
      (e2 q*e79 q+(e3064 q*e79 q+(e3111 q*e79 q+e3065 q*e79 q)))+e3113 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e3064,e3065,e3103,e3107,e3111,e3113,e3477,e4034,e4035,e4036,e4037,e4038,e4039,e4040,e4041,e4042,e4043,e4044,e4045]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4320 q= -(e3104 q*((e34 q-e79 q)/2))+e3108 q*e79 q+
      (e3068 q*e79 q+(e2 q*e79 q+(e3067 q*e79 q+e3112 q*e79 q)))+e3113 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e3067,e3068,e3104,e3108,e3112,e3113,e3477,e4309,e4310,e4311,e4312,e4313,e4314,e4315,e4316,e4317,e4318,e4319,e4320]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3372 q= -(e3205 q*((e34 q-e55 q)/2))+e2 q*e63 q+
      (e3218 q*e55 q+(e3165 q*e63 q+(e2 q*e63 q+e3197 q*e63 q)))+e3222 q*e55 q
    dsimp only [e1,e2,e26,e389,e390,e3362,e3363,e3364,e3365,e3366,e3367,e3368,e3369,e3370,e3371,e3372]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3651 q= -(e3208 q*((e34 q-e63 q)/2))+e3198 q*e63 q+
      (e3167 q*e55 q+(e3219 q*e63 q+(e3175 q*e63 q+e2 q*e63 q)))+e3222 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3175,e3198,e3639,e3640,e3641,e3642,e3643,e3644,e3645,e3646,e3647,e3648,e3649,e3650,e3651]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3929 q= -(e3214 q*((e34 q-e63 q)/2))+e3199 q*e63 q+
      (e2 q*e55 q+(e3176 q*e63 q+(e3220 q*e63 q+e3185 q*e63 q)))+e3222 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3176,e3185,e3199,e3214,e3220,e3650,e3918,e3919,e3920,e3921,e3922,e3923,e3924,e3925,e3926,e3927,e3928,e3929]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4228 q= -(e3217 q*((e34 q-e63 q)/2))+e3200 q*e63 q+
      (e3195 q*e55 q+(e2 q*e63 q+(e3186 q*e63 q+e3221 q*e63 q)))+e3222 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3186,e3200,e3650,e4217,e4218,e4219,e4220,e4221,e4222,e4223,e4224,e4225,e4226,e4227,e4228]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3458 q= -(e3205 q*((e34 q-e1661 q)/2))+e2 q*e63 q+
      (e3218 q*e1661 q+(e3165 q*e1661 q+(e2 q*e63 q+e3197 q*e63 q)))+e3222 q*e1661 q
    dsimp only [e1,e2,e26,e1887,e1888,e3365,e3449,e3450,e3451,e3452,e3453,e3454,e3455,e3456,e3457,e3458]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3734 q= -(e3208 q*((e34 q-e1661 q)/2))+e3198 q*e63 q+
      (e3167 q*e1661 q+(e3219 q*e1661 q+(e3175 q*e63 q+e2 q*e63 q)))+e3222 q*e1661 q
    dsimp only [e1,e2,e26,e1887,e1888,e3175,e3198,e3457,e3642,e3648,e3725,e3726,e3727,e3728,e3729,e3730,e3731,e3732,e3733,e3734]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4019 q= -(e3214 q*((e34 q-e63 q)/2))+e3199 q*e63 q+
      (e2 q*e1661 q+(e3176 q*e1661 q+(e3220 q*e63 q+e3185 q*e63 q)))+e3222 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3176,e3185,e3199,e3214,e3220,e3650,e3919,e3921,e3923,e3924,e3925,e3927,e4014,e4015,e4016,e4017,e4018,e4019]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4301 q= -(e3217 q*((e34 q-e63 q)/2))+e3200 q*e63 q+
      (e3195 q*e1661 q+(e2 q*e1661 q+(e3186 q*e63 q+e3221 q*e63 q)))+e3222 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3186,e3200,e3650,e4218,e4220,e4222,e4223,e4224,e4226,e4296,e4297,e4298,e4299,e4300,e4301]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3510 q= -(e3205 q*((e34 q-e71 q)/2))+e2 q*e71 q+
      (e3218 q*e71 q+(e3165 q*e71 q+(e2 q*e75 q+e3197 q*e71 q)))+e3222 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e3500,e3501,e3502,e3503,e3504,e3505,e3506,e3507,e3508,e3509,e3510]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3785 q= -(e3208 q*((e34 q-e71 q)/2))+e3198 q*e75 q+
      (e3167 q*e71 q+(e3219 q*e71 q+(e3175 q*e75 q+e2 q*e71 q)))+e3222 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e3175,e3198,e3509,e3774,e3775,e3776,e3777,e3778,e3779,e3780,e3781,e3782,e3783,e3784,e3785]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4078 q= -(e3214 q*((e34 q-e75 q)/2))+e3199 q*e71 q+
      (e2 q*e71 q+(e3176 q*e71 q+(e3220 q*e75 q+e3185 q*e71 q)))+e3222 q*e75 q
    dsimp only [e1,e2,e26,e1396,e1397,e3176,e3185,e3199,e3214,e3220,e4066,e4067,e4068,e4069,e4070,e4071,e4072,e4073,e4074,e4075,e4076,e4077,e4078]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4348 q= -(e3217 q*((e34 q-e71 q)/2))+e3200 q*e75 q+
      (e3195 q*e71 q+(e2 q*e71 q+(e3186 q*e75 q+e3221 q*e71 q)))+e3222 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e3186,e3200,e3509,e4337,e4338,e4339,e4340,e4341,e4342,e4343,e4344,e4345,e4346,e4347,e4348]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3527 q= -(e3205 q*((e34 q-e79 q)/2))+e2 q*e79 q+
      (e3218 q*e79 q+(e3165 q*e79 q+(e2 q*e79 q+e3197 q*e79 q)))+e3222 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e3517,e3518,e3519,e3520,e3521,e3522,e3523,e3524,e3525,e3526,e3527]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3803 q= -(e3208 q*((e34 q-e79 q)/2))+e3198 q*e79 q+
      (e3167 q*e79 q+(e3219 q*e79 q+(e3175 q*e79 q+e2 q*e79 q)))+e3222 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e3175,e3198,e3526,e3792,e3793,e3794,e3795,e3796,e3797,e3798,e3799,e3800,e3801,e3802,e3803]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4103 q= -(e3214 q*((e34 q-e79 q)/2))+e3199 q*e79 q+
      (e2 q*e79 q+(e3176 q*e79 q+(e3220 q*e79 q+e3185 q*e79 q)))+e3222 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e3176,e3185,e3199,e3214,e3220,e3526,e4092,e4093,e4094,e4095,e4096,e4097,e4098,e4099,e4100,e4101,e4102,e4103]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4366 q= -(e3217 q*((e34 q-e79 q)/2))+e3200 q*e79 q+
      (e3195 q*e79 q+(e2 q*e79 q+(e3186 q*e79 q+e3221 q*e79 q)))+e3222 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e3186,e3200,e3526,e4355,e4356,e4357,e4358,e4359,e4360,e4361,e4362,e4363,e4364,e4365,e4366]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3405 q= -(e3266 q*((e34 q-e55 q)/2))+e3270 q*e63 q+
      (e3274 q*e55 q+(e3224 q*e63 q+(e2 q*e63 q+e3235 q*e63 q)))+e3278 q*e55 q
    dsimp only [e1,e2,e26,e389,e390,e3224,e3235,e3266,e3270,e3274,e3278,e3393,e3394,e3395,e3396,e3397,e3398,e3399,e3400,e3401,e3402,e3403,e3404,e3405]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3683 q= -(e3267 q*((e34 q-e63 q)/2))+e3271 q*e63 q+
      (e3226 q*e55 q+(e3275 q*e63 q+(e3227 q*e63 q+e2 q*e63 q)))+e3278 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3226,e3227,e3267,e3271,e3275,e3278,e3671,e3672,e3673,e3674,e3675,e3676,e3677,e3678,e3679,e3680,e3681,e3682,e3683]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3967 q= -(e3268 q*((e34 q-e63 q)/2))+e3272 q*e63 q+
      (e2 q*e55 q+(e3229 q*e63 q+(e3276 q*e63 q+e3230 q*e63 q)))+e3278 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3229,e3230,e3268,e3272,e3276,e3278,e3682,e3956,e3957,e3958,e3959,e3960,e3961,e3962,e3963,e3964,e3965,e3966,e3967]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4258 q= -(e3269 q*((e34 q-e63 q)/2))+e3273 q*e63 q+
      (e3233 q*e55 q+(e2 q*e63 q+(e3232 q*e63 q+e3277 q*e63 q)))+e3278 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3232,e3233,e3269,e3273,e3277,e3278,e3682,e4247,e4248,e4249,e4250,e4251,e4252,e4253,e4254,e4255,e4256,e4257,e4258]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3489 q= -(e3266 q*((e34 q-e1661 q)/2))+e3270 q*e63 q+
      (e3274 q*e1661 q+(e3224 q*e1661 q+(e2 q*e63 q+e3235 q*e63 q)))+e3278 q*e1661 q
    dsimp only [e1,e2,e26,e1887,e1888,e3224,e3235,e3266,e3270,e3274,e3278,e3396,e3402,e3479,e3480,e3481,e3482,e3483,e3484,e3485,e3486,e3487,e3488,e3489]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3763 q= -(e3267 q*((e34 q-e1661 q)/2))+e3271 q*e63 q+
      (e3226 q*e1661 q+(e3275 q*e1661 q+(e3227 q*e63 q+e2 q*e63 q)))+e3278 q*e1661 q
    dsimp only [e1,e2,e26,e1887,e1888,e3226,e3227,e3267,e3271,e3275,e3278,e3488,e3674,e3680,e3754,e3755,e3756,e3757,e3758,e3759,e3760,e3761,e3762,e3763]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4051 q= -(e3268 q*((e34 q-e63 q)/2))+e3272 q*e63 q+
      (e2 q*e1661 q+(e3229 q*e1661 q+(e3276 q*e63 q+e3230 q*e63 q)))+e3278 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3229,e3230,e3268,e3272,e3276,e3278,e3682,e3957,e3959,e3961,e3962,e3963,e3965,e4046,e4047,e4048,e4049,e4050,e4051]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4326 q= -(e3269 q*((e34 q-e63 q)/2))+e3273 q*e63 q+
      (e3233 q*e1661 q+(e2 q*e1661 q+(e3232 q*e63 q+e3277 q*e63 q)))+e3278 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e3232,e3233,e3269,e3273,e3277,e3278,e3682,e4248,e4250,e4252,e4253,e4254,e4256,e4321,e4322,e4323,e4324,e4325,e4326]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3540 q= -(e3266 q*((e34 q-e71 q)/2))+e3270 q*e71 q+
      (e3274 q*e71 q+(e3224 q*e71 q+(e2 q*e75 q+e3235 q*e71 q)))+e3278 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e3224,e3235,e3266,e3270,e3274,e3278,e3528,e3529,e3530,e3531,e3532,e3533,e3534,e3535,e3536,e3537,e3538,e3539,e3540]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3815 q= -(e3267 q*((e34 q-e71 q)/2))+e3271 q*e75 q+
      (e3226 q*e71 q+(e3275 q*e71 q+(e3227 q*e75 q+e2 q*e71 q)))+e3278 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e3226,e3227,e3267,e3271,e3275,e3278,e3539,e3804,e3805,e3806,e3807,e3808,e3809,e3810,e3811,e3812,e3813,e3814,e3815]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4116 q= -(e3268 q*((e34 q-e75 q)/2))+e3272 q*e71 q+
      (e2 q*e71 q+(e3229 q*e71 q+(e3276 q*e75 q+e3230 q*e71 q)))+e3278 q*e75 q
    dsimp only [e1,e2,e26,e1396,e1397,e3229,e3230,e3268,e3272,e3276,e3278,e4104,e4105,e4106,e4107,e4108,e4109,e4110,e4111,e4112,e4113,e4114,e4115,e4116]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4378 q= -(e3269 q*((e34 q-e71 q)/2))+e3273 q*e75 q+
      (e3233 q*e71 q+(e2 q*e71 q+(e3232 q*e75 q+e3277 q*e71 q)))+e3278 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e3232,e3233,e3269,e3273,e3277,e3278,e3539,e4367,e4368,e4369,e4370,e4371,e4372,e4373,e4374,e4375,e4376,e4377,e4378]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3560 q= -(e3266 q*((e34 q-e79 q)/2))+e3270 q*e79 q+
      (e3274 q*e79 q+(e3224 q*e79 q+(e2 q*e79 q+e3235 q*e79 q)))+e3278 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e3224,e3235,e3266,e3270,e3274,e3278,e3548,e3549,e3550,e3551,e3552,e3553,e3554,e3555,e3556,e3557,e3558,e3559,e3560]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e3834 q= -(e3267 q*((e34 q-e79 q)/2))+e3271 q*e79 q+
      (e3226 q*e79 q+(e3275 q*e79 q+(e3227 q*e79 q+e2 q*e79 q)))+e3278 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e3226,e3227,e3267,e3271,e3275,e3278,e3559,e3823,e3824,e3825,e3826,e3827,e3828,e3829,e3830,e3831,e3832,e3833,e3834]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4142 q= -(e3268 q*((e34 q-e79 q)/2))+e3272 q*e79 q+
      (e2 q*e79 q+(e3229 q*e79 q+(e3276 q*e79 q+e3230 q*e79 q)))+e3278 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e3229,e3230,e3268,e3272,e3276,e3278,e3559,e4131,e4132,e4133,e4134,e4135,e4136,e4137,e4138,e4139,e4140,e4141,e4142]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e4397 q= -(e3269 q*((e34 q-e79 q)/2))+e3273 q*e79 q+
      (e3233 q*e79 q+(e2 q*e79 q+(e3232 q*e79 q+e3277 q*e79 q)))+e3278 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e3232,e3233,e3269,e3273,e3277,e3278,e3559,e4386,e4387,e4388,e4389,e4390,e4391,e4392,e4393,e4394,e4395,e4396,e4397]
    ring

theorem profileCoefficients_eq (q : ℝ) (i : Fin 4) :
    profileCoefficients q i=matrixCoefficients (fun v u => coefficientValues q v u i) := by
  funext m
  fin_cases i <;> fin_cases m
  · rfl
  · change e3339 q=e3325 q+e3338 q
    dsimp only [e1,e2,e3339]
  · change e3373 q=e3361 q+e3372 q
    dsimp only [e1,e2,e3373]
  · change e3406 q=e3392 q+e3405 q
    dsimp only [e1,e2,e3406]
  · rfl
  · change e3459 q=e3448 q+e3458 q
    dsimp only [e1,e2,e3459]
  · change e3490 q=e3478 q+e3489 q
    dsimp only [e1,e2,e3490]
  · rfl
  · change e3541 q=e3527 q+e3540 q
    dsimp only [e1,e2,e3541]
  · rfl
  · rfl
  · change e3617 q=e3603 q+e3616 q
    dsimp only [e1,e2,e3617]
  · change e3652 q=e3638 q+e3651 q
    dsimp only [e1,e2,e3652]
  · change e3684 q=e3670 q+e3683 q
    dsimp only [e1,e2,e3684]
  · rfl
  · change e3735 q=e3724 q+e3734 q
    dsimp only [e1,e2,e3735]
  · change e3764 q=e3753 q+e3763 q
    dsimp only [e1,e2,e3764]
  · rfl
  · change e3816 q=e3803 q+e3815 q
    dsimp only [e1,e2,e3816]
  · rfl
  · rfl
  · change e3891 q=e3878 q+e3890 q
    dsimp only [e1,e2,e3891]
  · change e3930 q=e3917 q+e3929 q
    dsimp only [e1,e2,e3930]
  · change e3968 q=e3955 q+e3967 q
    dsimp only [e1,e2,e3968]
  · rfl
  · change e4020 q=e4013 q+e4019 q
    dsimp only [e1,e2,e4020]
  · change e4052 q=e4045 q+e4051 q
    dsimp only [e1,e2,e4052]
  · rfl
  · change e4117 q=e4103 q+e4116 q
    dsimp only [e1,e2,e4117]
  · rfl
  · rfl
  · change e4196 q=e4183 q+e4195 q
    dsimp only [e1,e2,e4196]
  · change e4229 q=e4216 q+e4228 q
    dsimp only [e1,e2,e4229]
  · change e4259 q=e4246 q+e4258 q
    dsimp only [e1,e2,e4259]
  · rfl
  · change e4302 q=e4295 q+e4301 q
    dsimp only [e1,e2,e4302]
  · change e4327 q=e4320 q+e4326 q
    dsimp only [e1,e2,e4327]
  · rfl
  · change e4379 q=e4366 q+e4378 q
    dsimp only [e1,e2,e4379]
  · rfl

theorem flowCoefficients_eq (q : ℝ) (e : Fin 4) :
    flowCoefficients q e=fun m =>
      matrixCoefficients (fun v u => massVertices q v (edgeLeft e)*massVertices q u (edgeRight e)) m-
      matrixCoefficients (fun v u => massVertices q v 0*lowerVertices q u 0) m := by
  funext m
  fin_cases e <;> fin_cases m
  · change e400 q=(e55 q*e63 q)-(e55 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e388,e389,e390,e391,e398,e399,e400]
    ring
  · change e1897 q=(e55 q*e1661 q+e1661 q*e63 q)-(e55 q*((e34 q-e1661 q)/2)+e1661 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e1887,e1888,e1889,e1890,e1891,e1892,e1893,e1894,e1895,e1896,e1897]
    ring
  · change e413 q=(e55 q*e71 q+e71 q*e63 q)-(e55 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e392,e393,e394,e406,e407,e408,e409,e410,e411,e412,e413]
    ring
  · change e421 q=(e55 q*e79 q+e79 q*e63 q)-(e55 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e395,e396,e397,e414,e415,e416,e417,e418,e419,e420,e421]
    ring
  · change e1901 q=(e1661 q*e1661 q)-(e1661 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e1887,e1888,e1889,e1898,e1899,e1900,e1901]
    ring
  · change e1909 q=(e1661 q*e71 q+e71 q*e1661 q)-(e1661 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e1887,e1888,e1889,e1902,e1903,e1904,e1905,e1906,e1907,e1908,e1909]
    ring
  · change e1917 q=(e1661 q*e79 q+e79 q*e1661 q)-(e1661 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e395,e396,e397,e1887,e1888,e1889,e1910,e1911,e1912,e1913,e1914,e1915,e1916,e1917]
    ring
  · change e432 q=(e71 q*e71 q)-(e71 q*((e34 q-e71 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e429,e430,e431,e432]
    ring
  · change e440 q=(e71 q*e79 q+e79 q*e71 q)-(e71 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e71 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e395,e396,e397,e433,e434,e435,e436,e437,e438,e439,e440]
    ring
  · change e444 q=(e79 q*e79 q)-(e79 q*((e34 q-e79 q)/2))
    dsimp only [e1,e2,e26,e395,e396,e397,e441,e442,e443,e444]
    ring
  · change e446 q=(e63 q*e63 q)-(e55 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e398,e399,e445,e446]
    ring
  · change e1919 q=(e63 q*e63 q+e1661 q*e63 q)-(e55 q*((e34 q-e1661 q)/2)+e1661 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e445,e1887,e1888,e1889,e1891,e1893,e1894,e1895,e1896,e1918,e1919]
    ring
  · change e472 q=(e63 q*e75 q+e71 q*e63 q)-(e55 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e392,e393,e394,e407,e409,e410,e411,e412,e470,e471,e472]
    ring
  · change e456 q=(e63 q*e79 q+e79 q*e63 q)-(e55 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e395,e396,e397,e415,e417,e418,e419,e420,e454,e455,e456]
    ring
  · change e1920 q=(e1661 q*e63 q)-(e1661 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e1887,e1888,e1889,e1891,e1899,e1900,e1920]
    ring
  · change e3282 q=(e1661 q*e75 q+e71 q*e63 q)-(e1661 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e407,e1887,e1888,e1889,e1905,e1906,e1907,e1908,e3280,e3281,e3282]
    ring
  · change e1924 q=(e1661 q*e79 q+e79 q*e63 q)-(e1661 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e395,e396,e397,e415,e1887,e1888,e1889,e1910,e1913,e1914,e1915,e1916,e1923,e1924]
    ring
  · change e477 q=(e71 q*e75 q)-(e71 q*((e34 q-e71 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e430,e431,e476,e477]
    ring
  · change e480 q=(e71 q*e79 q+e79 q*e75 q)-(e71 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e71 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e395,e396,e397,e433,e436,e437,e438,e439,e478,e479,e480]
    ring
  · change e444 q=(e79 q*e79 q)-(e79 q*((e34 q-e79 q)/2))
    dsimp only [e1,e2,e26,e395,e396,e397,e441,e442,e443,e444]
    ring
  · change e446 q=(e63 q*e63 q)-(e55 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e398,e399,e445,e446]
    ring
  · change e1926 q=(e63 q*e63 q+e63 q*e63 q)-(e55 q*((e34 q-e1661 q)/2)+e1661 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e445,e1887,e1888,e1889,e1893,e1894,e1895,e1896,e1925,e1926]
    ring
  · change e3285 q=(e63 q*e71 q+e75 q*e63 q)-(e55 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e392,e393,e394,e409,e410,e411,e412,e451,e3283,e3284,e3285]
    ring
  · change e456 q=(e63 q*e79 q+e79 q*e63 q)-(e55 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e395,e396,e397,e415,e417,e418,e419,e420,e454,e455,e456]
    ring
  · change e1927 q=(e63 q*e63 q)-(e1661 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e445,e1887,e1888,e1889,e1899,e1900,e1927]
    ring
  · change e3286 q=(e63 q*e71 q+e75 q*e63 q)-(e1661 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e451,e1887,e1888,e1889,e1905,e1906,e1907,e1908,e3283,e3284,e3286]
    ring
  · change e1929 q=(e63 q*e79 q+e79 q*e63 q)-(e1661 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e395,e396,e397,e415,e454,e455,e1887,e1888,e1889,e1913,e1914,e1915,e1916,e1929]
    ring
  · change e492 q=(e75 q*e71 q)-(e71 q*((e34 q-e71 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e430,e431,e491,e492]
    ring
  · change e495 q=(e75 q*e79 q+e79 q*e71 q)-(e71 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e71 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e395,e396,e397,e434,e436,e437,e438,e439,e493,e494,e495]
    ring
  · change e444 q=(e79 q*e79 q)-(e79 q*((e34 q-e79 q)/2))
    dsimp only [e1,e2,e26,e395,e396,e397,e441,e442,e443,e444]
    ring
  · change e481 q=(e63 q*e55 q)-(e55 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e398,e399,e447,e481]
    ring
  · change e1932 q=(e63 q*e1661 q+e63 q*e55 q)-(e55 q*((e34 q-e1661 q)/2)+e1661 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e447,e1887,e1888,e1889,e1893,e1894,e1895,e1896,e1930,e1931,e1932]
    ring
  · change e3288 q=(e63 q*e71 q+e71 q*e55 q)-(e55 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e392,e393,e394,e409,e410,e411,e412,e451,e460,e3287,e3288]
    ring
  · change e488 q=(e63 q*e79 q+e79 q*e55 q)-(e55 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e395,e396,e397,e417,e418,e419,e420,e454,e464,e487,e488]
    ring
  · change e1933 q=(e63 q*e1661 q)-(e1661 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e1887,e1888,e1889,e1899,e1900,e1930,e1933]
    ring
  · change e3290 q=(e63 q*e71 q+e71 q*e1661 q)-(e1661 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e451,e1887,e1888,e1889,e1903,e1905,e1906,e1907,e1908,e3289,e3290]
    ring
  · change e1938 q=(e63 q*e79 q+e79 q*e1661 q)-(e1661 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e395,e396,e397,e454,e1887,e1888,e1889,e1911,e1913,e1914,e1915,e1916,e1937,e1938]
    ring
  · change e432 q=(e71 q*e71 q)-(e71 q*((e34 q-e71 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e429,e430,e431,e432]
    ring
  · change e440 q=(e71 q*e79 q+e79 q*e71 q)-(e71 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e71 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e395,e396,e397,e433,e434,e435,e436,e437,e438,e439,e440]
    ring
  · change e444 q=(e79 q*e79 q)-(e79 q*((e34 q-e79 q)/2))
    dsimp only [e1,e2,e26,e395,e396,e397,e441,e442,e443,e444]
    ring

end KuramotoCore.QuarterKernel.RootMass2
#print axioms KuramotoCore.QuarterKernel.RootMass2.coefficientValues_eq
#print axioms KuramotoCore.QuarterKernel.RootMass2.profileCoefficients_eq
#print axioms KuramotoCore.QuarterKernel.RootMass2.flowCoefficients_eq
