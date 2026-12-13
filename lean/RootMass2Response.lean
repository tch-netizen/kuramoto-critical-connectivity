import RootMassData2

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass2.Critical
open RootAlgebraicIntervals

theorem cosMatrix_representation (q : ℝ) :
    cosMatrix q 2=rankTwoMatrix (e219 q) (e3121 q) (e3122 q)
      (fun i => responseBasis q 0 i 0) (fun i => responseBasis q 0 i 1) := by
  funext i j
  fin_cases i <;> fin_cases j
  · change e219 q=(e219 q)*(e1 q)*(e1 q)+
      (e3121 q)*(e1 q)*(e2 q)+
      (e3121 q)*(e2 q)*(e1 q)+
      (e3122 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3121,e3122]
    ring
  · change e3135 q=(e219 q)*(e1 q)*(e3120 q)+
      (e3121 q)*(e1 q)*(e2 q)+
      (e3121 q)*(e2 q)*(e3120 q)+
      (e3122 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3121,e3122,e3135]
    ring
  · change e240 q=(e219 q)*(e1 q)*(e218 q)+
      (e3121 q)*(e1 q)*(e2 q)+
      (e3121 q)*(e2 q)*(e218 q)+
      (e3122 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e240,e3121,e3122]
    ring
  · change e3121 q=(e219 q)*(e1 q)*(e2 q)+
      (e3121 q)*(e1 q)*(e1 q)+
      (e3121 q)*(e2 q)*(e2 q)+
      (e3122 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e3121,e3122]
    ring
  · change e238 q=(e219 q)*(e1 q)*(e215 q)+
      (e3121 q)*(e1 q)*(e2 q)+
      (e3121 q)*(e2 q)*(e215 q)+
      (e3122 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e238,e3121,e3122]
    ring
  · change e3136 q=(e219 q)*(e3120 q)*(e1 q)+
      (e3121 q)*(e3120 q)*(e2 q)+
      (e3121 q)*(e2 q)*(e1 q)+
      (e3122 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3121,e3122,e3136]
    ring
  · change e3138 q=(e219 q)*(e3120 q)*(e3120 q)+
      (e3121 q)*(e3120 q)*(e2 q)+
      (e3121 q)*(e2 q)*(e3120 q)+
      (e3122 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3121,e3122,e3136,e3138]
    ring
  · change e3139 q=(e219 q)*(e3120 q)*(e218 q)+
      (e3121 q)*(e3120 q)*(e2 q)+
      (e3121 q)*(e2 q)*(e218 q)+
      (e3122 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3121,e3122,e3136,e3139]
    ring
  · change e3137 q=(e219 q)*(e3120 q)*(e2 q)+
      (e3121 q)*(e3120 q)*(e1 q)+
      (e3121 q)*(e2 q)*(e2 q)+
      (e3122 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e3121,e3122,e3137]
    ring
  · change e3140 q=(e219 q)*(e3120 q)*(e215 q)+
      (e3121 q)*(e3120 q)*(e2 q)+
      (e3121 q)*(e2 q)*(e215 q)+
      (e3122 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3121,e3122,e3136,e3140]
    ring
  · change e251 q=(e219 q)*(e218 q)*(e1 q)+
      (e3121 q)*(e218 q)*(e2 q)+
      (e3121 q)*(e2 q)*(e1 q)+
      (e3122 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e251,e3121,e3122]
    ring
  · change e3142 q=(e219 q)*(e218 q)*(e3120 q)+
      (e3121 q)*(e218 q)*(e2 q)+
      (e3121 q)*(e2 q)*(e3120 q)+
      (e3122 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e251,e3121,e3122,e3142]
    ring
  · change e255 q=(e219 q)*(e218 q)*(e218 q)+
      (e3121 q)*(e218 q)*(e2 q)+
      (e3121 q)*(e2 q)*(e218 q)+
      (e3122 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e251,e255,e3121,e3122]
    ring
  · change e3141 q=(e219 q)*(e218 q)*(e2 q)+
      (e3121 q)*(e218 q)*(e1 q)+
      (e3121 q)*(e2 q)*(e2 q)+
      (e3122 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e3121,e3122,e3141]
    ring
  · change e253 q=(e219 q)*(e218 q)*(e215 q)+
      (e3121 q)*(e218 q)*(e2 q)+
      (e3121 q)*(e2 q)*(e215 q)+
      (e3122 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e251,e253,e3121,e3122]
    ring
  · change e3121 q=(e219 q)*(e2 q)*(e1 q)+
      (e3121 q)*(e2 q)*(e2 q)+
      (e3121 q)*(e1 q)*(e1 q)+
      (e3122 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e3121,e3122]
    ring
  · change e3143 q=(e219 q)*(e2 q)*(e3120 q)+
      (e3121 q)*(e2 q)*(e2 q)+
      (e3121 q)*(e1 q)*(e3120 q)+
      (e3122 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e3121,e3122,e3143]
    ring
  · change e3144 q=(e219 q)*(e2 q)*(e218 q)+
      (e3121 q)*(e2 q)*(e2 q)+
      (e3121 q)*(e1 q)*(e218 q)+
      (e3122 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e3121,e3122,e3144]
    ring
  · change e3122 q=(e219 q)*(e2 q)*(e2 q)+
      (e3121 q)*(e2 q)*(e1 q)+
      (e3121 q)*(e1 q)*(e2 q)+
      (e3122 q)*(e1 q)*(e1 q)
    dsimp only [e1,e2,e3121,e3122]
    ring
  · change e3145 q=(e219 q)*(e2 q)*(e215 q)+
      (e3121 q)*(e2 q)*(e2 q)+
      (e3121 q)*(e1 q)*(e215 q)+
      (e3122 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e3121,e3122,e3145]
    ring
  · change e241 q=(e219 q)*(e215 q)*(e1 q)+
      (e3121 q)*(e215 q)*(e2 q)+
      (e3121 q)*(e2 q)*(e1 q)+
      (e3122 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e241,e3121,e3122]
    ring
  · change e3147 q=(e219 q)*(e215 q)*(e3120 q)+
      (e3121 q)*(e215 q)*(e2 q)+
      (e3121 q)*(e2 q)*(e3120 q)+
      (e3122 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e241,e3121,e3122,e3147]
    ring
  · change e245 q=(e219 q)*(e215 q)*(e218 q)+
      (e3121 q)*(e215 q)*(e2 q)+
      (e3121 q)*(e2 q)*(e218 q)+
      (e3122 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e241,e245,e3121,e3122]
    ring
  · change e3146 q=(e219 q)*(e215 q)*(e2 q)+
      (e3121 q)*(e215 q)*(e1 q)+
      (e3121 q)*(e2 q)*(e2 q)+
      (e3122 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e3121,e3122,e3146]
    ring
  · change e243 q=(e219 q)*(e215 q)*(e215 q)+
      (e3121 q)*(e215 q)*(e2 q)+
      (e3121 q)*(e2 q)*(e215 q)+
      (e3122 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e241,e243,e3121,e3122]
    ring
theorem cosMatrix_nonneg (q : ℝ) (X t v : Fin 4→ℝ) (ω : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hp : ∀ y,0≤responseQuad X t v ω y) :
    0≤responsePair (cosMatrix q 2) X t v ω := by
  rw [cosMatrix_representation]
  apply responsePair_rankTwo_nonneg
  · exact s2_response0_lead q hq
  · have h := s2_response0_det q hq
    dsimp only [e1,e2,e3121,e3122,e3123,e3125,e3126] at h ⊢
    nlinarith only [h]
  · exact hp

theorem sinMatrix_representation (q : ℝ) :
    sinMatrix q 2=rankTwoMatrix (e208 q) (e3129 q) (e3130 q)
      (fun i => responseBasis q 1 i 0) (fun i => responseBasis q 1 i 1) := by
  funext i j
  fin_cases i <;> fin_cases j
  · change e208 q=(e208 q)*(e1 q)*(e1 q)+
      (e3129 q)*(e1 q)*(e2 q)+
      (e3129 q)*(e2 q)*(e1 q)+
      (e3130 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130]
    ring
  · change e3148 q=(e208 q)*(e1 q)*(e3128 q)+
      (e3129 q)*(e1 q)*(e2 q)+
      (e3129 q)*(e2 q)*(e3128 q)+
      (e3130 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130,e3148]
    ring
  · change e3149 q=(e208 q)*(e1 q)*(e196 q)+
      (e3129 q)*(e1 q)*(e2 q)+
      (e3129 q)*(e2 q)*(e196 q)+
      (e3130 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130,e3149]
    ring
  · change e3129 q=(e208 q)*(e1 q)*(e2 q)+
      (e3129 q)*(e1 q)*(e1 q)+
      (e3129 q)*(e2 q)*(e2 q)+
      (e3130 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e3129,e3130]
    ring
  · change e3149 q=(e208 q)*(e1 q)*(e196 q)+
      (e3129 q)*(e1 q)*(e2 q)+
      (e3129 q)*(e2 q)*(e196 q)+
      (e3130 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130,e3149]
    ring
  · change e3150 q=(e208 q)*(e3128 q)*(e1 q)+
      (e3129 q)*(e3128 q)*(e2 q)+
      (e3129 q)*(e2 q)*(e1 q)+
      (e3130 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130,e3150]
    ring
  · change e3152 q=(e208 q)*(e3128 q)*(e3128 q)+
      (e3129 q)*(e3128 q)*(e2 q)+
      (e3129 q)*(e2 q)*(e3128 q)+
      (e3130 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130,e3150,e3152]
    ring
  · change e3153 q=(e208 q)*(e3128 q)*(e196 q)+
      (e3129 q)*(e3128 q)*(e2 q)+
      (e3129 q)*(e2 q)*(e196 q)+
      (e3130 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130,e3150,e3153]
    ring
  · change e3151 q=(e208 q)*(e3128 q)*(e2 q)+
      (e3129 q)*(e3128 q)*(e1 q)+
      (e3129 q)*(e2 q)*(e2 q)+
      (e3130 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e3129,e3130,e3151]
    ring
  · change e3153 q=(e208 q)*(e3128 q)*(e196 q)+
      (e3129 q)*(e3128 q)*(e2 q)+
      (e3129 q)*(e2 q)*(e196 q)+
      (e3130 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130,e3150,e3153]
    ring
  · change e3154 q=(e208 q)*(e196 q)*(e1 q)+
      (e3129 q)*(e196 q)*(e2 q)+
      (e3129 q)*(e2 q)*(e1 q)+
      (e3130 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130,e3154]
    ring
  · change e3156 q=(e208 q)*(e196 q)*(e3128 q)+
      (e3129 q)*(e196 q)*(e2 q)+
      (e3129 q)*(e2 q)*(e3128 q)+
      (e3130 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130,e3154,e3156]
    ring
  · change e3157 q=(e208 q)*(e196 q)*(e196 q)+
      (e3129 q)*(e196 q)*(e2 q)+
      (e3129 q)*(e2 q)*(e196 q)+
      (e3130 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130,e3154,e3157]
    ring
  · change e3155 q=(e208 q)*(e196 q)*(e2 q)+
      (e3129 q)*(e196 q)*(e1 q)+
      (e3129 q)*(e2 q)*(e2 q)+
      (e3130 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e3129,e3130,e3155]
    ring
  · change e3157 q=(e208 q)*(e196 q)*(e196 q)+
      (e3129 q)*(e196 q)*(e2 q)+
      (e3129 q)*(e2 q)*(e196 q)+
      (e3130 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130,e3154,e3157]
    ring
  · change e3129 q=(e208 q)*(e2 q)*(e1 q)+
      (e3129 q)*(e2 q)*(e2 q)+
      (e3129 q)*(e1 q)*(e1 q)+
      (e3130 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130]
    ring
  · change e3158 q=(e208 q)*(e2 q)*(e3128 q)+
      (e3129 q)*(e2 q)*(e2 q)+
      (e3129 q)*(e1 q)*(e3128 q)+
      (e3130 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130,e3158]
    ring
  · change e3159 q=(e208 q)*(e2 q)*(e196 q)+
      (e3129 q)*(e2 q)*(e2 q)+
      (e3129 q)*(e1 q)*(e196 q)+
      (e3130 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130,e3159]
    ring
  · change e3130 q=(e208 q)*(e2 q)*(e2 q)+
      (e3129 q)*(e2 q)*(e1 q)+
      (e3129 q)*(e1 q)*(e2 q)+
      (e3130 q)*(e1 q)*(e1 q)
    dsimp only [e1,e2,e3129,e3130]
    ring
  · change e3159 q=(e208 q)*(e2 q)*(e196 q)+
      (e3129 q)*(e2 q)*(e2 q)+
      (e3129 q)*(e1 q)*(e196 q)+
      (e3130 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130,e3159]
    ring
  · change e3154 q=(e208 q)*(e196 q)*(e1 q)+
      (e3129 q)*(e196 q)*(e2 q)+
      (e3129 q)*(e2 q)*(e1 q)+
      (e3130 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130,e3154]
    ring
  · change e3156 q=(e208 q)*(e196 q)*(e3128 q)+
      (e3129 q)*(e196 q)*(e2 q)+
      (e3129 q)*(e2 q)*(e3128 q)+
      (e3130 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130,e3154,e3156]
    ring
  · change e3157 q=(e208 q)*(e196 q)*(e196 q)+
      (e3129 q)*(e196 q)*(e2 q)+
      (e3129 q)*(e2 q)*(e196 q)+
      (e3130 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130,e3154,e3157]
    ring
  · change e3155 q=(e208 q)*(e196 q)*(e2 q)+
      (e3129 q)*(e196 q)*(e1 q)+
      (e3129 q)*(e2 q)*(e2 q)+
      (e3130 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e3129,e3130,e3155]
    ring
  · change e3157 q=(e208 q)*(e196 q)*(e196 q)+
      (e3129 q)*(e196 q)*(e2 q)+
      (e3129 q)*(e2 q)*(e196 q)+
      (e3130 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e3129,e3130,e3154,e3157]
    ring
theorem sinMatrix_nonneg (q : ℝ) (X t v : Fin 4→ℝ) (ω : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hp : ∀ y,0≤responseQuad X t v ω y) :
    0≤responsePair (sinMatrix q 2) X t v ω := by
  rw [sinMatrix_representation]
  apply responsePair_rankTwo_nonneg
  · exact s2_response1_lead q hq
  · have h := s2_response1_det q hq
    dsimp only [e1,e2,e3129,e3130,e3131,e3133,e3134] at h ⊢
    nlinarith only [h]
  · exact hp

end KuramotoCore.QuarterKernel.RootMass2.Critical
#print axioms KuramotoCore.QuarterKernel.RootMass2.Critical.cosMatrix_representation
#print axioms KuramotoCore.QuarterKernel.RootMass2.Critical.sinMatrix_representation
#print axioms KuramotoCore.QuarterKernel.RootMass2.Critical.cosMatrix_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass2.Critical.sinMatrix_nonneg
