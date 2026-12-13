import RootCriticalAliases

namespace KuramotoCore.QuarterKernel.RootCriticalZeros
open RootAlgebraicIntervals RootCriticalAliases

set_option maxHeartbeats 12000000 in
theorem zero_3516 : e3516 S7Explicit.canonicalQ=0 := by
  have hv : criticalV≠0 := ne_of_gt (lt_trans (by norm_num) critical_ranges.2.2.1)
  have ht : criticalA+criticalB≠0 := ne_of_gt (add_pos critical_weights.1 critical_weights.2.1)
  have hid : e3516 S7Explicit.canonicalQ=
      -(criticalM/(criticalA+criticalB))*(criticalB*criticalK0^2+criticalLambda/criticalV^2-criticalBeta*criticalD+(criticalA+criticalB)) := by
    dsimp only [e3516,e3515,e3514,e3513,e3512,e3511,e3510,e3509,e3508,e3507,e3506,e3505,e3504,e3503,e3502,e3501,e3500,e3307,e3305,e3222,e3218,e3205,e3204,e3203,e3202,e3201,e3197,e3196,e3195,e3194,e3193,e3192,e3191,e3165,e3164,e3163,e3162,e3161,e3160,e3152,e3150,e3149,e3148,e3138,e3136,e3135,e3128,e3127,e3120,e3119,e3118,e3117,e3116,e3115,e492,e491,e477,e476,e431,e430,e394,e393,e392,e275,e271,e265,e240,e238,e219,e218,e215,e208,e204,e203,e201,e200,e196,e195,e194,e193,e46,e26,e15]
    simp only [e25_alias,e27_alias,e29_alias,e34_alias,e50_alias,e52_alias,
      e53_alias,e71_alias,e75_alias,mu_mass_identity]
    dsimp only [criticalBeta,criticalLambda,criticalL,criticalK0,criticalK1,criticalKC]
    field_simp [hv,ht]
    ring
  rw [critical_coefficient_zero] at hid
  ring_nf at hid
  exact hid

set_option maxHeartbeats 12000000 in
theorem zero_3791 : e3791 S7Explicit.canonicalQ=0 := by
  have hv : criticalV≠0 := ne_of_gt (lt_trans (by norm_num) critical_ranges.2.2.1)
  have ht : criticalA+criticalB≠0 := ne_of_gt (add_pos critical_weights.1 critical_weights.2.1)
  have hid : e3791 S7Explicit.canonicalQ=
      -(criticalM/(2*(criticalA+criticalB)))*(criticalA*(2*criticalKC^2-8*criticalD*criticalKC)+2*criticalB*criticalK1^2+criticalLambda*(1-criticalD)+2*(criticalA+criticalB)) := by
    dsimp only [e3791,e3790,e3789,e3788,e3787,e3786,e3785,e3784,e3783,e3782,e3781,e3780,e3779,e3778,e3777,e3776,e3775,e3774,e3586,e3584,e3509,e3222,e3219,e3208,e3207,e3206,e3198,e3175,e3167,e3166,e3165,e3164,e3163,e3162,e3161,e3160,e3157,e3154,e3149,e3148,e3135,e3128,e3127,e3120,e3119,e3118,e3117,e3116,e3115,e492,e491,e477,e476,e431,e430,e394,e393,e392,e318,e317,e316,e275,e271,e255,e251,e240,e219,e218,e208,e204,e203,e196,e195,e194,e193,e46,e26,e15]
    simp only [e25_alias,e27_alias,e29_alias,e34_alias,e50_alias,e52_alias,
      e53_alias,e71_alias,e75_alias,mu_mass_identity]
    dsimp only [criticalBeta,criticalLambda,criticalL,criticalK0,criticalK1,criticalKC]
    field_simp [hv,ht]
    ring
  rw [critical_coefficient_one] at hid
  ring_nf at hid
  exact hid

set_option maxHeartbeats 12000000 in
theorem zero_4354 : e4354 S7Explicit.canonicalQ=0 := by
  have hv : criticalV≠0 := ne_of_gt (lt_trans (by norm_num) critical_ranges.2.2.1)
  have ht : criticalA+criticalB≠0 := ne_of_gt (add_pos critical_weights.1 critical_weights.2.1)
  have hid : e4354 S7Explicit.canonicalQ=
      -(criticalM/(2*(criticalA+criticalB)))*(criticalA*(2*criticalKC^2-8*criticalD*criticalKC)+2*criticalB*criticalK1^2+criticalLambda*(1-criticalD)+2*(criticalA+criticalB)) := by
    dsimp only [e4354,e4353,e4352,e4351,e4350,e4349,e4348,e4347,e4346,e4345,e4344,e4343,e4342,e4341,e4340,e4339,e4338,e4337,e4170,e4168,e3509,e3222,e3221,e3217,e3216,e3215,e3200,e3195,e3194,e3193,e3192,e3191,e3186,e3157,e3154,e3149,e3148,e3135,e3128,e3127,e3120,e3119,e3118,e3117,e3116,e3115,e492,e491,e477,e476,e431,e430,e394,e393,e392,e307,e306,e305,e265,e243,e241,e238,e219,e215,e208,e201,e200,e196,e195,e194,e193,e46,e26,e15]
    simp only [e25_alias,e27_alias,e29_alias,e34_alias,e50_alias,e52_alias,
      e53_alias,e71_alias,e75_alias,mu_mass_identity]
    dsimp only [criticalBeta,criticalLambda,criticalL,criticalK0,criticalK1,criticalKC]
    field_simp [hv,ht]
    ring
  rw [critical_coefficient_one] at hid
  ring_nf at hid
  exact hid

end KuramotoCore.QuarterKernel.RootCriticalZeros

#print axioms KuramotoCore.QuarterKernel.RootCriticalZeros.zero_3516
#print axioms KuramotoCore.QuarterKernel.RootCriticalZeros.zero_3791
#print axioms KuramotoCore.QuarterKernel.RootCriticalZeros.zero_4354

