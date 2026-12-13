import RootCriticalAliases

namespace KuramotoCore.QuarterKernel.RootCriticalZeros
open RootAlgebraicIntervals RootCriticalAliases

set_option maxHeartbeats 12000000 in
theorem zero_2161 : e2161 S7Explicit.canonicalQ=0 := by
  have hv : criticalV≠0 := ne_of_gt (lt_trans (by norm_num) critical_ranges.2.2.1)
  have ht : criticalA+criticalB≠0 := ne_of_gt (add_pos critical_weights.1 critical_weights.2.1)
  have hid : e2161 S7Explicit.canonicalQ=
      -(criticalM/(2*(criticalA+criticalB)))*(criticalA*(2*criticalKC^2-8*criticalD*criticalKC)+2*criticalB*criticalK1^2+criticalLambda*(1-criticalD)+2*(criticalA+criticalB)) := by
    dsimp only [e2161,e2160,e2159,e2158,e2157,e2156,e2155,e2154,e2153,e2152,e2151,e2150,e2149,e2148,e2147,e1955,e1953,e1820,e1819,e1818,e1815,e1810,e707,e698,e697,e696,e492,e491,e477,e476,e431,e430,e394,e393,e392,e330,e326,e307,e306,e305,e266,e265,e264,e263,e262,e261,e260,e259,e243,e241,e239,e238,e230,e228,e227,e226,e219,e217,e216,e215,e208,e207,e206,e205,e202,e201,e200,e199,e198,e197,e196,e195,e194,e193,e46,e26,e15]
    simp only [e25_alias,e27_alias,e29_alias,e34_alias,e50_alias,e52_alias,
      e53_alias,e71_alias,e75_alias,mu_mass_identity]
    dsimp only [criticalBeta,criticalLambda,criticalL,criticalK0,criticalK1,criticalKC]
    field_simp [hv,ht]
    ring
  rw [critical_coefficient_one] at hid
  ring_nf at hid
  exact hid

set_option maxHeartbeats 12000000 in
theorem zero_2407 : e2407 S7Explicit.canonicalQ=0 := by
  have hv : criticalV≠0 := ne_of_gt (lt_trans (by norm_num) critical_ranges.2.2.1)
  have ht : criticalA+criticalB≠0 := ne_of_gt (add_pos critical_weights.1 critical_weights.2.1)
  have hid : e2407 S7Explicit.canonicalQ=
      -(criticalM/(criticalA+criticalB))*(criticalB*criticalK0^2+criticalLambda/criticalV^2-criticalBeta*criticalD+(criticalA+criticalB)) := by
    dsimp only [e2407,e2406,e2405,e2404,e2403,e2229,e2227,e992,e991,e990,e989,e988,e987,e986,e985,e984,e983,e982,e707,e492,e491,e477,e476,e431,e430,e394,e393,e392,e330,e327,e313,e312,e311,e310,e309,e276,e275,e274,e273,e272,e271,e270,e269,e268,e267,e266,e265,e264,e263,e262,e261,e260,e259,e249,e246,e240,e239,e238,e235,e232,e227,e226,e219,e218,e217,e216,e215,e208,e207,e206,e205,e204,e203,e202,e201,e200,e199,e198,e197,e196,e195,e194,e193,e46,e26,e15]
    simp only [e25_alias,e27_alias,e29_alias,e34_alias,e50_alias,e52_alias,
      e53_alias,e71_alias,e75_alias,mu_mass_identity]
    dsimp only [criticalBeta,criticalLambda,criticalL,criticalK0,criticalK1,criticalKC]
    field_simp [hv,ht]
    ring
  rw [critical_coefficient_zero] at hid
  ring_nf at hid
  exact hid

set_option maxHeartbeats 12000000 in
theorem zero_2643 : e2643 S7Explicit.canonicalQ=0 := by
  have hv : criticalV≠0 := ne_of_gt (lt_trans (by norm_num) critical_ranges.2.2.1)
  have ht : criticalA+criticalB≠0 := ne_of_gt (add_pos critical_weights.1 critical_weights.2.1)
  have hid : e2643 S7Explicit.canonicalQ=
      -(criticalM/(2*(criticalA+criticalB)))*(criticalA*(2*criticalKC^2-8*criticalD*criticalKC)+2*criticalB*criticalK1^2+criticalLambda*(1-criticalD)+2*(criticalA+criticalB)) := by
    dsimp only [e2643,e2642,e2641,e2640,e2639,e2638,e2637,e2636,e2635,e2634,e2633,e2632,e2631,e2630,e2629,e2463,e2461,e1823,e1822,e1821,e1816,e1800,e1258,e1257,e1256,e707,e492,e491,e477,e476,e431,e430,e394,e393,e392,e330,e328,e318,e317,e316,e278,e277,e276,e275,e274,e273,e272,e271,e270,e269,e261,e259,e255,e251,e240,e239,e230,e228,e227,e226,e219,e218,e217,e216,e208,e207,e206,e205,e204,e203,e202,e199,e198,e197,e196,e195,e194,e193,e26,e15]
    simp only [e25_alias,e27_alias,e29_alias,e34_alias,e50_alias,e52_alias,
      e53_alias,e71_alias,e75_alias,mu_mass_identity]
    dsimp only [criticalBeta,criticalLambda,criticalL,criticalK0,criticalK1,criticalKC]
    field_simp [hv,ht]
    ring
  rw [critical_coefficient_one] at hid
  ring_nf at hid
  exact hid

end KuramotoCore.QuarterKernel.RootCriticalZeros

#print axioms KuramotoCore.QuarterKernel.RootCriticalZeros.zero_2161
#print axioms KuramotoCore.QuarterKernel.RootCriticalZeros.zero_2407
#print axioms KuramotoCore.QuarterKernel.RootCriticalZeros.zero_2643

