import RootAlgebraicIntervals
import QuarterMatrixPositive
import QuarterGlobalCertificate

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass0
open RootAlgebraicIntervals

noncomputable def massVertices (q : ℝ) : Fin 4→Fin 4→ℝ := ![![(e55 q),(e63 q),(e63 q),(e63 q)],![(e55 q),(e67 q),(e55 q),(e67 q)],![(e71 q),(e71 q),(e71 q),(e75 q)],![(e79 q),(e79 q),(e79 q),(e79 q)]]
noncomputable def upperVertices (q : ℝ) : Fin 4→Fin 4→ℝ := ![![(e63 q),(e63 q),(e63 q),(e63 q)],![(e67 q),(e55 q),(e67 q),(e55 q)],![(e75 q),(e71 q),(e75 q),(e71 q)],![(e79 q),(e79 q),(e79 q),(e79 q)]]
noncomputable def beta (q : ℝ) : Fin 4→Fin 4→ℝ := ![![(e122 q),(e123 q),(e124 q),(e125 q)],![(e179 q),(e180 q),(e181 q),(e182 q)],![(e308 q),(e313 q),(e319 q),(e325 q)],![(e374 q),(e375 q),(e376 q),(e377 q)]]
noncomputable def gamma (q : ℝ) : Fin 4→Fin 4→ℝ := ![![(e126 q),(e127 q),(e128 q),(e129 q)],![(e183 q),(e184 q),(e185 q),(e186 q)],![(e300 q),(e2 q),(e301 q),(e302 q)],![(e378 q),(e379 q),(e380 q),(e381 q)]]
noncomputable def cov (q : ℝ) : Fin 4→Fin 4→Fin 2→Fin 2→ℝ := ![![![![(e80 q),(e81 q)],![(e81 q),(e82 q)]],![![(e83 q),(e84 q)],![(e84 q),(e85 q)]],![![(e86 q),(e87 q)],![(e87 q),(e88 q)]],![![(e89 q),(e90 q)],![(e90 q),(e91 q)]]],![![![(e137 q),(e138 q)],![(e138 q),(e139 q)]],![![(e140 q),(e141 q)],![(e141 q),(e142 q)]],![![(e143 q),(e144 q)],![(e144 q),(e145 q)]],![![(e146 q),(e147 q)],![(e147 q),(e148 q)]]],![![![(e266 q),(e264 q)],![(e264 q),(e268 q)]],![![(e276 q),(e274 q)],![(e274 q),(e278 q)]],![![(e284 q),(e283 q)],![(e283 q),(e285 q)]],![![(e294 q),(e293 q)],![(e293 q),(e295 q)]]],![![![(e332 q),(e333 q)],![(e333 q),(e334 q)]],![![(e335 q),(e336 q)],![(e336 q),(e337 q)]],![![(e338 q),(e339 q)],![(e339 q),(e340 q)]],![![(e341 q),(e342 q)],![(e342 q),(e343 q)]]]]
noncomputable def cosMatrix (q : ℝ) : Fin 4→Fin 5→Fin 5→ℝ := ![![![(e92 q),(e93 q),(e94 q),(e95 q),(e96 q)],![(e93 q),(e97 q),(e98 q),(e99 q),(e100 q)],![(e94 q),(e98 q),(e101 q),(e102 q),(e103 q)],![(e95 q),(e99 q),(e102 q),(e104 q),(e105 q)],![(e96 q),(e100 q),(e103 q),(e105 q),(e106 q)]],![![(e149 q),(e150 q),(e151 q),(e152 q),(e153 q)],![(e150 q),(e154 q),(e155 q),(e156 q),(e157 q)],![(e151 q),(e155 q),(e158 q),(e159 q),(e160 q)],![(e152 q),(e156 q),(e159 q),(e161 q),(e162 q)],![(e153 q),(e157 q),(e160 q),(e162 q),(e163 q)]],![![(e208 q),(e226 q),(e227 q),(e226 q),(e209 q)],![(e228 q),(e230 q),(e231 q),(e230 q),(e229 q)],![(e232 q),(e234 q),(e235 q),(e234 q),(e233 q)],![(e228 q),(e230 q),(e231 q),(e230 q),(e229 q)],![(e209 q),(e236 q),(e237 q),(e236 q),(e210 q)]],![![(e344 q),(e345 q),(e346 q),(e347 q),(e348 q)],![(e345 q),(e349 q),(e350 q),(e351 q),(e352 q)],![(e346 q),(e350 q),(e353 q),(e354 q),(e355 q)],![(e347 q),(e351 q),(e354 q),(e356 q),(e357 q)],![(e348 q),(e352 q),(e355 q),(e357 q),(e358 q)]]]
noncomputable def sinMatrix (q : ℝ) : Fin 4→Fin 5→Fin 5→ℝ := ![![![(e107 q),(e108 q),(e109 q),(e110 q),(e111 q)],![(e108 q),(e112 q),(e113 q),(e114 q),(e115 q)],![(e109 q),(e113 q),(e116 q),(e117 q),(e118 q)],![(e110 q),(e114 q),(e117 q),(e119 q),(e120 q)],![(e111 q),(e115 q),(e118 q),(e120 q),(e121 q)]],![![(e164 q),(e165 q),(e166 q),(e167 q),(e168 q)],![(e165 q),(e169 q),(e170 q),(e171 q),(e172 q)],![(e166 q),(e170 q),(e173 q),(e174 q),(e175 q)],![(e167 q),(e171 q),(e174 q),(e176 q),(e177 q)],![(e168 q),(e172 q),(e175 q),(e177 q),(e178 q)]],![![(e219 q),(e238 q),(e239 q),(e240 q),(e220 q)],![(e241 q),(e243 q),(e244 q),(e245 q),(e242 q)],![(e246 q),(e248 q),(e249 q),(e250 q),(e247 q)],![(e251 q),(e253 q),(e254 q),(e255 q),(e252 q)],![(e220 q),(e256 q),(e257 q),(e258 q),(e221 q)]],![![(e359 q),(e360 q),(e361 q),(e362 q),(e363 q)],![(e360 q),(e364 q),(e365 q),(e366 q),(e367 q)],![(e361 q),(e365 q),(e368 q),(e369 q),(e370 q)],![(e362 q),(e366 q),(e369 q),(e371 q),(e372 q)],![(e363 q),(e367 q),(e370 q),(e372 q),(e373 q)]]]
noncomputable def massCoefficients (q : ℝ) : Fin 4→Fin 4→Fin 4→ℝ := ![![![(e130 q),(e80 q),(e2 q),(e91 q)],![(e82 q),(e131 q),(e83 q),(e2 q)],![(e2 q),(e85 q),(e132 q),(e86 q)],![(e89 q),(e2 q),(e88 q),(e133 q)]],![![(e187 q),(e137 q),(e2 q),(e148 q)],![(e139 q),(e188 q),(e140 q),(e2 q)],![(e2 q),(e142 q),(e189 q),(e143 q)],![(e146 q),(e2 q),(e145 q),(e190 q)]],![![(e326 q),(e266 q),(e2 q),(e295 q)],![(e268 q),(e327 q),(e276 q),(e2 q)],![(e2 q),(e278 q),(e328 q),(e284 q)],![(e294 q),(e2 q),(e285 q),(e329 q)]],![![(e382 q),(e332 q),(e2 q),(e343 q)],![(e334 q),(e383 q),(e335 q),(e2 q)],![(e2 q),(e337 q),(e384 q),(e338 q)],![(e341 q),(e2 q),(e340 q),(e385 q)]]]
noncomputable def scales (q : ℝ) : Fin 4→ℝ := ![(e134 q),(e191 q),(e330 q),(e386 q)]
noncomputable def coefficientValues (q : ℝ) : Fin 4→Fin 4→Fin 4→ℝ := ![![![(e508 q),(e784 q),(e1059 q),(e1337 q)],![(e527 q),(e809 q),(e1082 q),(e1364 q)],![(e563 q),(e844 q),(e1116 q),(e1405 q)],![(e596 q),(e874 q),(e1147 q),(e1443 q)]],![![(e540 q),(e822 q),(e1094 q),(e1376 q)],![(e627 q),(e909 q),(e1181 q),(e1480 q)],![(e649 q),(e930 q),(e1202 q),(e1506 q)],![(e677 q),(e959 q),(e1233 q),(e1543 q)]],![![(e576 q),(e855 q),(e1128 q),(e1417 q)],![(e657 q),(e940 q),(e1214 q),(e1517 q)],![(e708 q),(e991 q),(e1267 q),(e1581 q)],![(e727 q),(e1007 q),(e1285 q),(e1606 q)]],![![(e609 q),(e887 q),(e1159 q),(e1455 q)],![(e685 q),(e971 q),(e1245 q),(e1554 q)],![(e740 q),(e1019 q),(e1297 q),(e1619 q)],![(e760 q),(e1038 q),(e1316 q),(e1645 q)]]]
noncomputable def profileCoefficients (q : ℝ) : Fin 4→Fin 10→ℝ := ![![(e508 q),(e541 q),(e577 q),(e610 q),(e627 q),(e658 q),(e686 q),(e708 q),(e741 q),(e760 q)],![(e784 q),(e823 q),(e856 q),(e888 q),(e909 q),(e941 q),(e972 q),(e991 q),(e1020 q),(e1038 q)],![(e1059 q),(e1095 q),(e1129 q),(e1160 q),(e1181 q),(e1215 q),(e1246 q),(e1267 q),(e1298 q),(e1316 q)],![(e1337 q),(e1377 q),(e1418 q),(e1456 q),(e1480 q),(e1518 q),(e1555 q),(e1581 q),(e1620 q),(e1645 q)]]
noncomputable def flowCoefficients (q : ℝ) : Fin 4→Fin 10→ℝ := ![![(e400 q),(e405 q),(e413 q),(e421 q),(e422 q),(e425 q),(e428 q),(e432 q),(e440 q),(e444 q)],![(e446 q),(e450 q),(e453 q),(e456 q),(e458 q),(e462 q),(e466 q),(e432 q),(e440 q),(e444 q)],![(e446 q),(e469 q),(e472 q),(e456 q),(e422 q),(e475 q),(e428 q),(e477 q),(e480 q),(e444 q)],![(e481 q),(e483 q),(e486 q),(e488 q),(e458 q),(e490 q),(e466 q),(e492 q),(e495 q),(e444 q)]]
noncomputable def responseBasis (q : ℝ) : Fin 2→Fin 5→Fin 2→ℝ := ![![![(e1 q),(e2 q)],![(e205 q),(e2 q)],![(e207 q),(e2 q)],![(e205 q),(e2 q)],![(e2 q),(e1 q)]],![![(e1 q),(e2 q)],![(e215 q),(e2 q)],![(e217 q),(e2 q)],![(e218 q),(e2 q)],![(e2 q),(e1 q)]]]
noncomputable def responseParameters (q : ℝ) : Fin 2→Fin 2→Fin 2→ℝ := ![![![(e208 q),(e209 q)],![(e209 q),(e210 q)]],![![(e219 q),(e220 q)],![(e220 q),(e221 q)]]]
noncomputable def remainderPositive (q : ℝ) : Fin 4→Fin 4→Fin 4→ℝ := ![![![(e519 q),(e550 q),(e583 q),(e619 q)],![0,(e636 q),(e664 q),(e695 q)],![0,0,(e2 q),(e747 q)],![0,0,0,(e769 q)]],![![(e795 q),(e832 q),(e862 q),(e897 q)],![0,(e918 q),(e947 q),(e981 q)],![0,0,(e2 q),(e1026 q)],![0,0,0,(e1047 q)]],![![(e1070 q),(e1104 q),(e1135 q),(e1169 q)],![0,(e1190 q),(e1221 q),(e1255 q)],![0,0,(e2 q),(e1304 q)],![0,0,0,(e1325 q)]],![![(e1353 q),(e1390 q),(e1431 q),(e1469 q)],![0,(e1493 q),(e1531 q),(e1568 q)],![0,0,(e1594 q),(e1633 q)],![0,0,0,(e1657 q)]]]
noncomputable def eta : Fin 4→Fin 4→ℝ := ![![0,0,(157415709/10000000),(1/250000)],![0,0,(63/1000000),(49/5000000)],![0,0,(199/2500000),(367/5000000)],![(47/5000000),(581/10000000),(589/10000000),(47/5000000)]]
noncomputable def remainderGram : Fin 4→Fin 4→Fin 4→ℝ := ![![![0,0,(3729/10000000),(-22177/10000000)],![0,0,(3/500000),(425939/2500000)],![0,0,0,0],![0,0,(-929/2500000),(1061/2000000)]],![![0,(-4469/10000000),(-237/5000000),(-93923/10000000)],![0,(-1/10000000),(5357/1000000),(-1251/500000)],![0,0,0,0],![0,(-817/10000000),(2523/10000000),(513583/10000000)]],![![0,(-103/5000000),(-201587/10000000),(-446783/1250000)],![0,(-7/2500000),(426249/10000000),(-845701/5000000)],![0,0,0,0],![0,(-291/400000),(2017/5000000),(21527/2000000)]],![![(97/625000),(1171/2500000),(-1/1250000),(-1/10000000)],![(1/5000000),(-1/5000000),(-61393/10000000),(-3533/5000000)],![0,0,(-229/10000000),(237001/1250000)],![(1597/5000000),(-569/2500000),(21/5000000),(1/2000000)]]]
noncomputable def lowerVertices (q : ℝ) (v i : Fin 4) : ℝ := (e34 q-massVertices q v i)/2

theorem massCoefficients_eq (q : ℝ) (v : Fin 4) :
    massCoefficients q v=matrixH (cov q v) (cosMatrix q v) (sinMatrix q v) := by
  funext i j
  fin_cases v <;> fin_cases i <;> fin_cases j
  · change e130 q=e97 q+e112 q
    norm_num only [e130,e97,e112]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e131 q=e101 q+e116 q
    norm_num only [e131,e101,e116]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e132 q=e104 q+e119 q
    norm_num only [e132,e104,e119]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e133 q=e106 q+e121 q
    norm_num only [e133,e106,e121]
  · change e187 q=e154 q+e169 q
    norm_num only [e187,e154,e169]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e188 q=e158 q+e173 q
    norm_num only [e188,e158,e173]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e189 q=e161 q+e176 q
    norm_num only [e189,e161,e176]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e190 q=e163 q+e178 q
    norm_num only [e190,e163,e178]
  · change e326 q=e230 q+e243 q
    norm_num only [e326,e230,e243]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e327 q=e235 q+e249 q
    norm_num only [e327,e235,e249]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e328 q=e230 q+e255 q
    norm_num only [e328,e230,e255]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e329 q=e210 q+e221 q
    norm_num only [e329,e210,e221]
  · change e382 q=e349 q+e364 q
    norm_num only [e382,e349,e364]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e383 q=e353 q+e368 q
    norm_num only [e383,e353,e368]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e384 q=e356 q+e371 q
    norm_num only [e384,e356,e371]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e385 q=e358 q+e373 q
    norm_num only [e385,e358,e373]

theorem scales_eq (q : ℝ) (v : Fin 4) :
    scales q v=cosMatrix q v 0 0+sinMatrix q v 0 0 := by
  fin_cases v <;> norm_num [scales,cosMatrix,sinMatrix,
    e134,e191,e330,e386,e92,e93,e94,e95,e96,e97,e98,e99,e100,e101,e102,e103,e104,e105,e106,e107,e108,e109,e110,e111,e112,e113,e114,e115,e116,e117,e118,e119,e120,e121,e149,e150,e151,e152,e153,e154,e155,e156,e157,e158,e159,e160,e161,e162,e163,e164,e165,e166,e167,e168,e169,e170,e171,e172,e173,e174,e175,e176,e177,e178,e209,e210,e220,e221,e344,e345,e346,e347,e348,e349,e350,e351,e352,e353,e354,e355,e356,e357,e358,e359,e360,e361,e362,e363,e364,e365,e366,e367,e368,e369,e370,e371,e372,e373]

theorem gamma_nonneg (q : ℝ) (v i : Fin 4) : 0≤gamma q v i := by
  fin_cases v <;> fin_cases i <;> norm_num [gamma,e2,e126,e127,e128,e129,e183,e184,e185,e186,e300,e301,e302,e378,e379,e380,e381]

theorem eta_nonneg (i e : Fin 4) : 0≤eta i e := by
  fin_cases i <;> fin_cases e <;> norm_num [eta]

theorem beta_nonneg (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v i : Fin 4) :
    0≤beta q v i := by
  fin_cases v <;> fin_cases i
  · norm_num [beta,e122]
  · norm_num [beta,e123]
  · norm_num [beta,e124]
  · norm_num [beta,e125]
  · norm_num [beta,e179]
  · norm_num [beta,e180]
  · norm_num [beta,e181]
  · norm_num [beta,e182]
  · exact (s0_critical_beta0 q hq).le
  · exact (s0_critical_beta1 q hq).le
  · exact (s0_critical_beta2 q hq).le
  · exact (s0_critical_beta3 q).le
  · norm_num [beta,e374]
  · norm_num [beta,e375]
  · norm_num [beta,e376]
  · norm_num [beta,e377]

theorem scales_lower (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) :
    (1/2:ℝ)≤scales q v := by
  fin_cases v
  · norm_num [scales,e134]
  · norm_num [scales,e191]
  · have h := s0_v2_scale_half q hq
    change (1/2:ℝ)≤e330 q
    dsimp only [e331,e135] at h
    linarith only [h]
  · norm_num [scales,e386]

theorem remainder_nonneg (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (i v w : Fin 4) :
    0≤remainderPositive q i v w := by
  fin_cases i <;> fin_cases v <;> fin_cases w
  · exact (s0_N0_0_0 q hq).le
  · exact (s0_N0_0_1 q hq).le
  · exact (s0_N0_0_2 q hq).le
  · exact (s0_N0_0_3 q hq).le
  · norm_num [remainderPositive]
  · exact (s0_N0_1_1 q hq).le
  · exact (s0_N0_1_2 q hq).le
  · exact (s0_N0_1_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive,e2]
  · exact (s0_N0_2_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · exact (s0_N0_3_3 q hq).le
  · exact (s0_N1_0_0 q hq).le
  · exact (s0_N1_0_1 q hq).le
  · exact (s0_N1_0_2 q hq).le
  · exact (s0_N1_0_3 q hq).le
  · norm_num [remainderPositive]
  · exact (s0_N1_1_1 q hq).le
  · exact (s0_N1_1_2 q hq).le
  · exact (s0_N1_1_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive,e2]
  · exact (s0_N1_2_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · exact (s0_N1_3_3 q hq).le
  · exact (s0_N2_0_0 q hq).le
  · exact (s0_N2_0_1 q hq).le
  · exact (s0_N2_0_2 q hq).le
  · exact (s0_N2_0_3 q hq).le
  · norm_num [remainderPositive]
  · exact (s0_N2_1_1 q hq).le
  · exact (s0_N2_1_2 q hq).le
  · exact (s0_N2_1_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive,e2]
  · exact (s0_N2_2_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · exact (s0_N2_3_3 q hq).le
  · exact (s0_N3_0_0 q hq).le
  · exact (s0_N3_0_1 q hq).le
  · exact (s0_N3_0_2 q hq).le
  · exact (s0_N3_0_3 q hq).le
  · norm_num [remainderPositive]
  · exact (s0_N3_1_1 q hq).le
  · exact (s0_N3_1_2 q hq).le
  · exact (s0_N3_1_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · exact (s0_N3_2_2 q hq).le
  · exact (s0_N3_2_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · exact (s0_N3_3_3 q hq).le

end KuramotoCore.QuarterKernel.RootMass0

#print axioms KuramotoCore.QuarterKernel.RootMass0.massCoefficients_eq
#print axioms KuramotoCore.QuarterKernel.RootMass0.scales_eq
#print axioms KuramotoCore.QuarterKernel.RootMass0.gamma_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass0.eta_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass0.beta_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass0.scales_lower
#print axioms KuramotoCore.QuarterKernel.RootMass0.remainder_nonneg
