import RootCriticalAliases

namespace KuramotoCore.QuarterKernel.RootCriticalZeros
open RootAlgebraicIntervals RootCriticalAliases

set_option maxHeartbeats 12000000 in
theorem zero_714 : e714 S7Explicit.canonicalQ=0 := by
  have hv : criticalV≠0 := ne_of_gt (lt_trans (by norm_num) critical_ranges.2.2.1)
  have ht : criticalA+criticalB≠0 := ne_of_gt (add_pos critical_weights.1 critical_weights.2.1)
  have hid : e714 S7Explicit.canonicalQ=
      -(criticalM/(2*(criticalA+criticalB)))*(criticalA*(2*criticalKC^2-8*criticalD*criticalKC)+2*criticalB*criticalK1^2+criticalLambda*(1-criticalD)+2*(criticalA+criticalB)) := by
    dsimp only [e714,e713,e712,e711,e710,e709,e708,e707,e706,e705,e704,e703,e702,e701,e700,e699,e698,e697,e696,e512,e510,e492,e491,e477,e476,e431,e430,e394,e393,e392,e330,e326,e308,e307,e306,e305,e304,e303,e300,e295,e266,e265,e264,e263,e262,e261,e260,e259,e243,e241,e239,e238,e230,e228,e227,e226,e219,e217,e216,e215,e208,e207,e206,e205,e202,e201,e200,e199,e198,e197,e196,e195,e194,e193,e46,e26,e15]
    simp only [e25_alias,e27_alias,e29_alias,e34_alias,e50_alias,e52_alias,
      e53_alias,e71_alias,e75_alias,mu_mass_identity]
    dsimp only [criticalBeta,criticalLambda,criticalL,criticalK0,criticalK1,criticalKC]
    field_simp [hv,ht]
    ring
  rw [critical_coefficient_one] at hid
  ring_nf at hid
  exact hid

set_option maxHeartbeats 12000000 in
theorem zero_997 : e997 S7Explicit.canonicalQ=0 := by
  have hv : criticalV≠0 := ne_of_gt (lt_trans (by norm_num) critical_ranges.2.2.1)
  have ht : criticalA+criticalB≠0 := ne_of_gt (add_pos critical_weights.1 critical_weights.2.1)
  have hid : e997 S7Explicit.canonicalQ=
      -(criticalM/(criticalA+criticalB))*(criticalB*criticalK0^2+criticalLambda/criticalV^2-criticalBeta*criticalD+(criticalA+criticalB)) := by
    dsimp only [e997,e996,e995,e994,e993,e992,e991,e990,e989,e988,e987,e986,e985,e984,e983,e982,e788,e786,e707,e492,e491,e477,e476,e431,e430,e394,e393,e392,e330,e327,e313,e312,e311,e310,e309,e276,e275,e274,e273,e272,e271,e270,e269,e268,e267,e266,e265,e264,e263,e262,e261,e260,e259,e249,e246,e240,e239,e238,e235,e232,e227,e226,e219,e218,e217,e216,e215,e208,e207,e206,e205,e204,e203,e202,e201,e200,e199,e198,e197,e196,e195,e194,e193,e46,e26,e15]
    simp only [e25_alias,e27_alias,e29_alias,e34_alias,e50_alias,e52_alias,
      e53_alias,e71_alias,e75_alias,mu_mass_identity]
    dsimp only [criticalBeta,criticalLambda,criticalL,criticalK0,criticalK1,criticalKC]
    field_simp [hv,ht]
    ring
  rw [critical_coefficient_zero] at hid
  ring_nf at hid
  exact hid

set_option maxHeartbeats 12000000 in
theorem zero_1273 : e1273 S7Explicit.canonicalQ=0 := by
  have hv : criticalV≠0 := ne_of_gt (lt_trans (by norm_num) critical_ranges.2.2.1)
  have ht : criticalA+criticalB≠0 := ne_of_gt (add_pos critical_weights.1 critical_weights.2.1)
  have hid : e1273 S7Explicit.canonicalQ=
      -(criticalM/(2*(criticalA+criticalB)))*(criticalA*(2*criticalKC^2-8*criticalD*criticalKC)+2*criticalB*criticalK1^2+criticalLambda*(1-criticalD)+2*(criticalA+criticalB)) := by
    dsimp only [e1273,e1272,e1271,e1270,e1269,e1268,e1267,e1266,e1265,e1264,e1263,e1262,e1261,e1260,e1259,e1258,e1257,e1256,e1063,e1061,e707,e492,e491,e477,e476,e431,e430,e394,e393,e392,e330,e328,e319,e318,e317,e316,e315,e314,e301,e284,e278,e277,e276,e275,e274,e273,e272,e271,e270,e269,e261,e259,e255,e251,e240,e239,e230,e228,e227,e226,e219,e218,e217,e216,e208,e207,e206,e205,e204,e203,e202,e199,e198,e197,e196,e195,e194,e193,e26,e15]
    simp only [e25_alias,e27_alias,e29_alias,e34_alias,e50_alias,e52_alias,
      e53_alias,e71_alias,e75_alias,mu_mass_identity]
    dsimp only [criticalBeta,criticalLambda,criticalL,criticalK0,criticalK1,criticalKC]
    field_simp [hv,ht]
    ring
  rw [critical_coefficient_one] at hid
  ring_nf at hid
  exact hid

end KuramotoCore.QuarterKernel.RootCriticalZeros

#print axioms KuramotoCore.QuarterKernel.RootCriticalZeros.zero_714
#print axioms KuramotoCore.QuarterKernel.RootCriticalZeros.zero_997
#print axioms KuramotoCore.QuarterKernel.RootCriticalZeros.zero_1273

