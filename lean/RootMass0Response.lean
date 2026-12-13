import RootMassData0

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass0.Critical
open RootAlgebraicIntervals

theorem cosMatrix_representation (q : ℝ) :
    cosMatrix q 2=rankTwoMatrix (e208 q) (e209 q) (e210 q)
      (fun i => responseBasis q 0 i 0) (fun i => responseBasis q 0 i 1) := by
  funext i j
  fin_cases i <;> fin_cases j
  · change e208 q=(e208 q)*(e1 q)*(e1 q)+
      (e209 q)*(e1 q)*(e2 q)+
      (e209 q)*(e2 q)*(e1 q)+
      (e210 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e209,e210]
    ring
  · change e226 q=(e208 q)*(e1 q)*(e205 q)+
      (e209 q)*(e1 q)*(e2 q)+
      (e209 q)*(e2 q)*(e205 q)+
      (e210 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e209,e210,e226]
    ring
  · change e227 q=(e208 q)*(e1 q)*(e207 q)+
      (e209 q)*(e1 q)*(e2 q)+
      (e209 q)*(e2 q)*(e207 q)+
      (e210 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e209,e210,e227]
    ring
  · change e226 q=(e208 q)*(e1 q)*(e205 q)+
      (e209 q)*(e1 q)*(e2 q)+
      (e209 q)*(e2 q)*(e205 q)+
      (e210 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e209,e210,e226]
    ring
  · change e209 q=(e208 q)*(e1 q)*(e2 q)+
      (e209 q)*(e1 q)*(e1 q)+
      (e209 q)*(e2 q)*(e2 q)+
      (e210 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e209,e210]
    ring
  · change e228 q=(e208 q)*(e205 q)*(e1 q)+
      (e209 q)*(e205 q)*(e2 q)+
      (e209 q)*(e2 q)*(e1 q)+
      (e210 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e209,e210,e228]
    ring
  · change e230 q=(e208 q)*(e205 q)*(e205 q)+
      (e209 q)*(e205 q)*(e2 q)+
      (e209 q)*(e2 q)*(e205 q)+
      (e210 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e209,e210,e228,e230]
    ring
  · change e231 q=(e208 q)*(e205 q)*(e207 q)+
      (e209 q)*(e205 q)*(e2 q)+
      (e209 q)*(e2 q)*(e207 q)+
      (e210 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e209,e210,e228,e231]
    ring
  · change e230 q=(e208 q)*(e205 q)*(e205 q)+
      (e209 q)*(e205 q)*(e2 q)+
      (e209 q)*(e2 q)*(e205 q)+
      (e210 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e209,e210,e228,e230]
    ring
  · change e229 q=(e208 q)*(e205 q)*(e2 q)+
      (e209 q)*(e205 q)*(e1 q)+
      (e209 q)*(e2 q)*(e2 q)+
      (e210 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e209,e210,e229]
    ring
  · change e232 q=(e208 q)*(e207 q)*(e1 q)+
      (e209 q)*(e207 q)*(e2 q)+
      (e209 q)*(e2 q)*(e1 q)+
      (e210 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e209,e210,e232]
    ring
  · change e234 q=(e208 q)*(e207 q)*(e205 q)+
      (e209 q)*(e207 q)*(e2 q)+
      (e209 q)*(e2 q)*(e205 q)+
      (e210 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e209,e210,e232,e234]
    ring
  · change e235 q=(e208 q)*(e207 q)*(e207 q)+
      (e209 q)*(e207 q)*(e2 q)+
      (e209 q)*(e2 q)*(e207 q)+
      (e210 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e209,e210,e232,e235]
    ring
  · change e234 q=(e208 q)*(e207 q)*(e205 q)+
      (e209 q)*(e207 q)*(e2 q)+
      (e209 q)*(e2 q)*(e205 q)+
      (e210 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e209,e210,e232,e234]
    ring
  · change e233 q=(e208 q)*(e207 q)*(e2 q)+
      (e209 q)*(e207 q)*(e1 q)+
      (e209 q)*(e2 q)*(e2 q)+
      (e210 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e209,e210,e233]
    ring
  · change e228 q=(e208 q)*(e205 q)*(e1 q)+
      (e209 q)*(e205 q)*(e2 q)+
      (e209 q)*(e2 q)*(e1 q)+
      (e210 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e209,e210,e228]
    ring
  · change e230 q=(e208 q)*(e205 q)*(e205 q)+
      (e209 q)*(e205 q)*(e2 q)+
      (e209 q)*(e2 q)*(e205 q)+
      (e210 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e209,e210,e228,e230]
    ring
  · change e231 q=(e208 q)*(e205 q)*(e207 q)+
      (e209 q)*(e205 q)*(e2 q)+
      (e209 q)*(e2 q)*(e207 q)+
      (e210 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e209,e210,e228,e231]
    ring
  · change e230 q=(e208 q)*(e205 q)*(e205 q)+
      (e209 q)*(e205 q)*(e2 q)+
      (e209 q)*(e2 q)*(e205 q)+
      (e210 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e209,e210,e228,e230]
    ring
  · change e229 q=(e208 q)*(e205 q)*(e2 q)+
      (e209 q)*(e205 q)*(e1 q)+
      (e209 q)*(e2 q)*(e2 q)+
      (e210 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e209,e210,e229]
    ring
  · change e209 q=(e208 q)*(e2 q)*(e1 q)+
      (e209 q)*(e2 q)*(e2 q)+
      (e209 q)*(e1 q)*(e1 q)+
      (e210 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e209,e210]
    ring
  · change e236 q=(e208 q)*(e2 q)*(e205 q)+
      (e209 q)*(e2 q)*(e2 q)+
      (e209 q)*(e1 q)*(e205 q)+
      (e210 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e209,e210,e236]
    ring
  · change e237 q=(e208 q)*(e2 q)*(e207 q)+
      (e209 q)*(e2 q)*(e2 q)+
      (e209 q)*(e1 q)*(e207 q)+
      (e210 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e209,e210,e237]
    ring
  · change e236 q=(e208 q)*(e2 q)*(e205 q)+
      (e209 q)*(e2 q)*(e2 q)+
      (e209 q)*(e1 q)*(e205 q)+
      (e210 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e209,e210,e236]
    ring
  · change e210 q=(e208 q)*(e2 q)*(e2 q)+
      (e209 q)*(e2 q)*(e1 q)+
      (e209 q)*(e1 q)*(e2 q)+
      (e210 q)*(e1 q)*(e1 q)
    dsimp only [e1,e2,e209,e210]
    ring
theorem cosMatrix_nonneg (q : ℝ) (X t v : Fin 4→ℝ) (ω : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hp : ∀ y,0≤responseQuad X t v ω y) :
    0≤responsePair (cosMatrix q 2) X t v ω := by
  rw [cosMatrix_representation]
  apply responsePair_rankTwo_nonneg
  · exact s0_response0_lead q hq
  · have h := s0_response0_det q hq
    dsimp only [e1,e2,e209,e210,e211,e213,e214] at h ⊢
    nlinarith only [h]
  · exact hp

theorem sinMatrix_representation (q : ℝ) :
    sinMatrix q 2=rankTwoMatrix (e219 q) (e220 q) (e221 q)
      (fun i => responseBasis q 1 i 0) (fun i => responseBasis q 1 i 1) := by
  funext i j
  fin_cases i <;> fin_cases j
  · change e219 q=(e219 q)*(e1 q)*(e1 q)+
      (e220 q)*(e1 q)*(e2 q)+
      (e220 q)*(e2 q)*(e1 q)+
      (e221 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e220,e221]
    ring
  · change e238 q=(e219 q)*(e1 q)*(e215 q)+
      (e220 q)*(e1 q)*(e2 q)+
      (e220 q)*(e2 q)*(e215 q)+
      (e221 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e220,e221,e238]
    ring
  · change e239 q=(e219 q)*(e1 q)*(e217 q)+
      (e220 q)*(e1 q)*(e2 q)+
      (e220 q)*(e2 q)*(e217 q)+
      (e221 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e220,e221,e239]
    ring
  · change e240 q=(e219 q)*(e1 q)*(e218 q)+
      (e220 q)*(e1 q)*(e2 q)+
      (e220 q)*(e2 q)*(e218 q)+
      (e221 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e220,e221,e240]
    ring
  · change e220 q=(e219 q)*(e1 q)*(e2 q)+
      (e220 q)*(e1 q)*(e1 q)+
      (e220 q)*(e2 q)*(e2 q)+
      (e221 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e220,e221]
    ring
  · change e241 q=(e219 q)*(e215 q)*(e1 q)+
      (e220 q)*(e215 q)*(e2 q)+
      (e220 q)*(e2 q)*(e1 q)+
      (e221 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e220,e221,e241]
    ring
  · change e243 q=(e219 q)*(e215 q)*(e215 q)+
      (e220 q)*(e215 q)*(e2 q)+
      (e220 q)*(e2 q)*(e215 q)+
      (e221 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e220,e221,e241,e243]
    ring
  · change e244 q=(e219 q)*(e215 q)*(e217 q)+
      (e220 q)*(e215 q)*(e2 q)+
      (e220 q)*(e2 q)*(e217 q)+
      (e221 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e220,e221,e241,e244]
    ring
  · change e245 q=(e219 q)*(e215 q)*(e218 q)+
      (e220 q)*(e215 q)*(e2 q)+
      (e220 q)*(e2 q)*(e218 q)+
      (e221 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e220,e221,e241,e245]
    ring
  · change e242 q=(e219 q)*(e215 q)*(e2 q)+
      (e220 q)*(e215 q)*(e1 q)+
      (e220 q)*(e2 q)*(e2 q)+
      (e221 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e220,e221,e242]
    ring
  · change e246 q=(e219 q)*(e217 q)*(e1 q)+
      (e220 q)*(e217 q)*(e2 q)+
      (e220 q)*(e2 q)*(e1 q)+
      (e221 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e220,e221,e246]
    ring
  · change e248 q=(e219 q)*(e217 q)*(e215 q)+
      (e220 q)*(e217 q)*(e2 q)+
      (e220 q)*(e2 q)*(e215 q)+
      (e221 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e220,e221,e246,e248]
    ring
  · change e249 q=(e219 q)*(e217 q)*(e217 q)+
      (e220 q)*(e217 q)*(e2 q)+
      (e220 q)*(e2 q)*(e217 q)+
      (e221 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e220,e221,e246,e249]
    ring
  · change e250 q=(e219 q)*(e217 q)*(e218 q)+
      (e220 q)*(e217 q)*(e2 q)+
      (e220 q)*(e2 q)*(e218 q)+
      (e221 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e220,e221,e246,e250]
    ring
  · change e247 q=(e219 q)*(e217 q)*(e2 q)+
      (e220 q)*(e217 q)*(e1 q)+
      (e220 q)*(e2 q)*(e2 q)+
      (e221 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e220,e221,e247]
    ring
  · change e251 q=(e219 q)*(e218 q)*(e1 q)+
      (e220 q)*(e218 q)*(e2 q)+
      (e220 q)*(e2 q)*(e1 q)+
      (e221 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e220,e221,e251]
    ring
  · change e253 q=(e219 q)*(e218 q)*(e215 q)+
      (e220 q)*(e218 q)*(e2 q)+
      (e220 q)*(e2 q)*(e215 q)+
      (e221 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e220,e221,e251,e253]
    ring
  · change e254 q=(e219 q)*(e218 q)*(e217 q)+
      (e220 q)*(e218 q)*(e2 q)+
      (e220 q)*(e2 q)*(e217 q)+
      (e221 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e220,e221,e251,e254]
    ring
  · change e255 q=(e219 q)*(e218 q)*(e218 q)+
      (e220 q)*(e218 q)*(e2 q)+
      (e220 q)*(e2 q)*(e218 q)+
      (e221 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e220,e221,e251,e255]
    ring
  · change e252 q=(e219 q)*(e218 q)*(e2 q)+
      (e220 q)*(e218 q)*(e1 q)+
      (e220 q)*(e2 q)*(e2 q)+
      (e221 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e220,e221,e252]
    ring
  · change e220 q=(e219 q)*(e2 q)*(e1 q)+
      (e220 q)*(e2 q)*(e2 q)+
      (e220 q)*(e1 q)*(e1 q)+
      (e221 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e220,e221]
    ring
  · change e256 q=(e219 q)*(e2 q)*(e215 q)+
      (e220 q)*(e2 q)*(e2 q)+
      (e220 q)*(e1 q)*(e215 q)+
      (e221 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e220,e221,e256]
    ring
  · change e257 q=(e219 q)*(e2 q)*(e217 q)+
      (e220 q)*(e2 q)*(e2 q)+
      (e220 q)*(e1 q)*(e217 q)+
      (e221 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e220,e221,e257]
    ring
  · change e258 q=(e219 q)*(e2 q)*(e218 q)+
      (e220 q)*(e2 q)*(e2 q)+
      (e220 q)*(e1 q)*(e218 q)+
      (e221 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e220,e221,e258]
    ring
  · change e221 q=(e219 q)*(e2 q)*(e2 q)+
      (e220 q)*(e2 q)*(e1 q)+
      (e220 q)*(e1 q)*(e2 q)+
      (e221 q)*(e1 q)*(e1 q)
    dsimp only [e1,e2,e220,e221]
    ring
theorem sinMatrix_nonneg (q : ℝ) (X t v : Fin 4→ℝ) (ω : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hp : ∀ y,0≤responseQuad X t v ω y) :
    0≤responsePair (sinMatrix q 2) X t v ω := by
  rw [sinMatrix_representation]
  apply responsePair_rankTwo_nonneg
  · exact s0_response1_lead q hq
  · have h := s0_response1_det q hq
    dsimp only [e1,e2,e220,e221,e222,e224,e225] at h ⊢
    nlinarith only [h]
  · exact hp

end KuramotoCore.QuarterKernel.RootMass0.Critical
#print axioms KuramotoCore.QuarterKernel.RootMass0.Critical.cosMatrix_representation
#print axioms KuramotoCore.QuarterKernel.RootMass0.Critical.sinMatrix_representation
#print axioms KuramotoCore.QuarterKernel.RootMass0.Critical.cosMatrix_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass0.Critical.sinMatrix_nonneg
