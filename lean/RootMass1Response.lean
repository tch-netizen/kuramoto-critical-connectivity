import RootMassData1

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass1.Critical
open RootAlgebraicIntervals

theorem cosMatrix_representation (q : ℝ) :
    cosMatrix q 2=rankTwoMatrix (e208 q) (e1774 q) (e1775 q)
      (fun i => responseBasis q 0 i 0) (fun i => responseBasis q 0 i 1) := by
  funext i j
  fin_cases i <;> fin_cases j
  · change e208 q=(e208 q)*(e1 q)*(e1 q)+
      (e1774 q)*(e1 q)*(e2 q)+
      (e1774 q)*(e2 q)*(e1 q)+
      (e1775 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e1774,e1775]
    ring
  · change e226 q=(e208 q)*(e1 q)*(e205 q)+
      (e1774 q)*(e1 q)*(e2 q)+
      (e1774 q)*(e2 q)*(e205 q)+
      (e1775 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e226,e1774,e1775]
    ring
  · change e227 q=(e208 q)*(e1 q)*(e207 q)+
      (e1774 q)*(e1 q)*(e2 q)+
      (e1774 q)*(e2 q)*(e207 q)+
      (e1775 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e227,e1774,e1775]
    ring
  · change e226 q=(e208 q)*(e1 q)*(e205 q)+
      (e1774 q)*(e1 q)*(e2 q)+
      (e1774 q)*(e2 q)*(e205 q)+
      (e1775 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e226,e1774,e1775]
    ring
  · change e1774 q=(e208 q)*(e1 q)*(e2 q)+
      (e1774 q)*(e1 q)*(e1 q)+
      (e1774 q)*(e2 q)*(e2 q)+
      (e1775 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e1774,e1775]
    ring
  · change e228 q=(e208 q)*(e205 q)*(e1 q)+
      (e1774 q)*(e205 q)*(e2 q)+
      (e1774 q)*(e2 q)*(e1 q)+
      (e1775 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e228,e1774,e1775]
    ring
  · change e230 q=(e208 q)*(e205 q)*(e205 q)+
      (e1774 q)*(e205 q)*(e2 q)+
      (e1774 q)*(e2 q)*(e205 q)+
      (e1775 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e228,e230,e1774,e1775]
    ring
  · change e231 q=(e208 q)*(e205 q)*(e207 q)+
      (e1774 q)*(e205 q)*(e2 q)+
      (e1774 q)*(e2 q)*(e207 q)+
      (e1775 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e228,e231,e1774,e1775]
    ring
  · change e230 q=(e208 q)*(e205 q)*(e205 q)+
      (e1774 q)*(e205 q)*(e2 q)+
      (e1774 q)*(e2 q)*(e205 q)+
      (e1775 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e228,e230,e1774,e1775]
    ring
  · change e1786 q=(e208 q)*(e205 q)*(e2 q)+
      (e1774 q)*(e205 q)*(e1 q)+
      (e1774 q)*(e2 q)*(e2 q)+
      (e1775 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e1774,e1775,e1786]
    ring
  · change e232 q=(e208 q)*(e207 q)*(e1 q)+
      (e1774 q)*(e207 q)*(e2 q)+
      (e1774 q)*(e2 q)*(e1 q)+
      (e1775 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e232,e1774,e1775]
    ring
  · change e234 q=(e208 q)*(e207 q)*(e205 q)+
      (e1774 q)*(e207 q)*(e2 q)+
      (e1774 q)*(e2 q)*(e205 q)+
      (e1775 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e232,e234,e1774,e1775]
    ring
  · change e235 q=(e208 q)*(e207 q)*(e207 q)+
      (e1774 q)*(e207 q)*(e2 q)+
      (e1774 q)*(e2 q)*(e207 q)+
      (e1775 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e232,e235,e1774,e1775]
    ring
  · change e234 q=(e208 q)*(e207 q)*(e205 q)+
      (e1774 q)*(e207 q)*(e2 q)+
      (e1774 q)*(e2 q)*(e205 q)+
      (e1775 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e232,e234,e1774,e1775]
    ring
  · change e1787 q=(e208 q)*(e207 q)*(e2 q)+
      (e1774 q)*(e207 q)*(e1 q)+
      (e1774 q)*(e2 q)*(e2 q)+
      (e1775 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e1774,e1775,e1787]
    ring
  · change e228 q=(e208 q)*(e205 q)*(e1 q)+
      (e1774 q)*(e205 q)*(e2 q)+
      (e1774 q)*(e2 q)*(e1 q)+
      (e1775 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e228,e1774,e1775]
    ring
  · change e230 q=(e208 q)*(e205 q)*(e205 q)+
      (e1774 q)*(e205 q)*(e2 q)+
      (e1774 q)*(e2 q)*(e205 q)+
      (e1775 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e228,e230,e1774,e1775]
    ring
  · change e231 q=(e208 q)*(e205 q)*(e207 q)+
      (e1774 q)*(e205 q)*(e2 q)+
      (e1774 q)*(e2 q)*(e207 q)+
      (e1775 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e228,e231,e1774,e1775]
    ring
  · change e230 q=(e208 q)*(e205 q)*(e205 q)+
      (e1774 q)*(e205 q)*(e2 q)+
      (e1774 q)*(e2 q)*(e205 q)+
      (e1775 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e228,e230,e1774,e1775]
    ring
  · change e1786 q=(e208 q)*(e205 q)*(e2 q)+
      (e1774 q)*(e205 q)*(e1 q)+
      (e1774 q)*(e2 q)*(e2 q)+
      (e1775 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e1774,e1775,e1786]
    ring
  · change e1774 q=(e208 q)*(e2 q)*(e1 q)+
      (e1774 q)*(e2 q)*(e2 q)+
      (e1774 q)*(e1 q)*(e1 q)+
      (e1775 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e1774,e1775]
    ring
  · change e1788 q=(e208 q)*(e2 q)*(e205 q)+
      (e1774 q)*(e2 q)*(e2 q)+
      (e1774 q)*(e1 q)*(e205 q)+
      (e1775 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e1774,e1775,e1788]
    ring
  · change e1789 q=(e208 q)*(e2 q)*(e207 q)+
      (e1774 q)*(e2 q)*(e2 q)+
      (e1774 q)*(e1 q)*(e207 q)+
      (e1775 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e1774,e1775,e1789]
    ring
  · change e1788 q=(e208 q)*(e2 q)*(e205 q)+
      (e1774 q)*(e2 q)*(e2 q)+
      (e1774 q)*(e1 q)*(e205 q)+
      (e1775 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e1774,e1775,e1788]
    ring
  · change e1775 q=(e208 q)*(e2 q)*(e2 q)+
      (e1774 q)*(e2 q)*(e1 q)+
      (e1774 q)*(e1 q)*(e2 q)+
      (e1775 q)*(e1 q)*(e1 q)
    dsimp only [e1,e2,e1774,e1775]
    ring
theorem cosMatrix_nonneg (q : ℝ) (X t v : Fin 4→ℝ) (ω : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hp : ∀ y,0≤responseQuad X t v ω y) :
    0≤responsePair (cosMatrix q 2) X t v ω := by
  rw [cosMatrix_representation]
  apply responsePair_rankTwo_nonneg
  · exact s1_response0_lead q hq
  · have h := s1_response0_det q hq
    dsimp only [e1,e2,e1774,e1775,e1776,e1778,e1779] at h ⊢
    nlinarith only [h]
  · exact hp

theorem sinMatrix_representation (q : ℝ) :
    sinMatrix q 2=rankTwoMatrix (e219 q) (e1780 q) (e1781 q)
      (fun i => responseBasis q 1 i 0) (fun i => responseBasis q 1 i 1) := by
  funext i j
  fin_cases i <;> fin_cases j
  · change e219 q=(e219 q)*(e1 q)*(e1 q)+
      (e1780 q)*(e1 q)*(e2 q)+
      (e1780 q)*(e2 q)*(e1 q)+
      (e1781 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e1780,e1781]
    ring
  · change e238 q=(e219 q)*(e1 q)*(e215 q)+
      (e1780 q)*(e1 q)*(e2 q)+
      (e1780 q)*(e2 q)*(e215 q)+
      (e1781 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e238,e1780,e1781]
    ring
  · change e239 q=(e219 q)*(e1 q)*(e217 q)+
      (e1780 q)*(e1 q)*(e2 q)+
      (e1780 q)*(e2 q)*(e217 q)+
      (e1781 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e239,e1780,e1781]
    ring
  · change e240 q=(e219 q)*(e1 q)*(e218 q)+
      (e1780 q)*(e1 q)*(e2 q)+
      (e1780 q)*(e2 q)*(e218 q)+
      (e1781 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e240,e1780,e1781]
    ring
  · change e1780 q=(e219 q)*(e1 q)*(e2 q)+
      (e1780 q)*(e1 q)*(e1 q)+
      (e1780 q)*(e2 q)*(e2 q)+
      (e1781 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e1780,e1781]
    ring
  · change e241 q=(e219 q)*(e215 q)*(e1 q)+
      (e1780 q)*(e215 q)*(e2 q)+
      (e1780 q)*(e2 q)*(e1 q)+
      (e1781 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e241,e1780,e1781]
    ring
  · change e243 q=(e219 q)*(e215 q)*(e215 q)+
      (e1780 q)*(e215 q)*(e2 q)+
      (e1780 q)*(e2 q)*(e215 q)+
      (e1781 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e241,e243,e1780,e1781]
    ring
  · change e244 q=(e219 q)*(e215 q)*(e217 q)+
      (e1780 q)*(e215 q)*(e2 q)+
      (e1780 q)*(e2 q)*(e217 q)+
      (e1781 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e241,e244,e1780,e1781]
    ring
  · change e245 q=(e219 q)*(e215 q)*(e218 q)+
      (e1780 q)*(e215 q)*(e2 q)+
      (e1780 q)*(e2 q)*(e218 q)+
      (e1781 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e241,e245,e1780,e1781]
    ring
  · change e1790 q=(e219 q)*(e215 q)*(e2 q)+
      (e1780 q)*(e215 q)*(e1 q)+
      (e1780 q)*(e2 q)*(e2 q)+
      (e1781 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e1780,e1781,e1790]
    ring
  · change e246 q=(e219 q)*(e217 q)*(e1 q)+
      (e1780 q)*(e217 q)*(e2 q)+
      (e1780 q)*(e2 q)*(e1 q)+
      (e1781 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e246,e1780,e1781]
    ring
  · change e248 q=(e219 q)*(e217 q)*(e215 q)+
      (e1780 q)*(e217 q)*(e2 q)+
      (e1780 q)*(e2 q)*(e215 q)+
      (e1781 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e246,e248,e1780,e1781]
    ring
  · change e249 q=(e219 q)*(e217 q)*(e217 q)+
      (e1780 q)*(e217 q)*(e2 q)+
      (e1780 q)*(e2 q)*(e217 q)+
      (e1781 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e246,e249,e1780,e1781]
    ring
  · change e250 q=(e219 q)*(e217 q)*(e218 q)+
      (e1780 q)*(e217 q)*(e2 q)+
      (e1780 q)*(e2 q)*(e218 q)+
      (e1781 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e246,e250,e1780,e1781]
    ring
  · change e1791 q=(e219 q)*(e217 q)*(e2 q)+
      (e1780 q)*(e217 q)*(e1 q)+
      (e1780 q)*(e2 q)*(e2 q)+
      (e1781 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e1780,e1781,e1791]
    ring
  · change e251 q=(e219 q)*(e218 q)*(e1 q)+
      (e1780 q)*(e218 q)*(e2 q)+
      (e1780 q)*(e2 q)*(e1 q)+
      (e1781 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e251,e1780,e1781]
    ring
  · change e253 q=(e219 q)*(e218 q)*(e215 q)+
      (e1780 q)*(e218 q)*(e2 q)+
      (e1780 q)*(e2 q)*(e215 q)+
      (e1781 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e251,e253,e1780,e1781]
    ring
  · change e254 q=(e219 q)*(e218 q)*(e217 q)+
      (e1780 q)*(e218 q)*(e2 q)+
      (e1780 q)*(e2 q)*(e217 q)+
      (e1781 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e251,e254,e1780,e1781]
    ring
  · change e255 q=(e219 q)*(e218 q)*(e218 q)+
      (e1780 q)*(e218 q)*(e2 q)+
      (e1780 q)*(e2 q)*(e218 q)+
      (e1781 q)*(e2 q)*(e2 q)
    dsimp only [e1,e2,e251,e255,e1780,e1781]
    ring
  · change e1792 q=(e219 q)*(e218 q)*(e2 q)+
      (e1780 q)*(e218 q)*(e1 q)+
      (e1780 q)*(e2 q)*(e2 q)+
      (e1781 q)*(e2 q)*(e1 q)
    dsimp only [e1,e2,e1780,e1781,e1792]
    ring
  · change e1780 q=(e219 q)*(e2 q)*(e1 q)+
      (e1780 q)*(e2 q)*(e2 q)+
      (e1780 q)*(e1 q)*(e1 q)+
      (e1781 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e1780,e1781]
    ring
  · change e1793 q=(e219 q)*(e2 q)*(e215 q)+
      (e1780 q)*(e2 q)*(e2 q)+
      (e1780 q)*(e1 q)*(e215 q)+
      (e1781 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e1780,e1781,e1793]
    ring
  · change e1794 q=(e219 q)*(e2 q)*(e217 q)+
      (e1780 q)*(e2 q)*(e2 q)+
      (e1780 q)*(e1 q)*(e217 q)+
      (e1781 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e1780,e1781,e1794]
    ring
  · change e1795 q=(e219 q)*(e2 q)*(e218 q)+
      (e1780 q)*(e2 q)*(e2 q)+
      (e1780 q)*(e1 q)*(e218 q)+
      (e1781 q)*(e1 q)*(e2 q)
    dsimp only [e1,e2,e1780,e1781,e1795]
    ring
  · change e1781 q=(e219 q)*(e2 q)*(e2 q)+
      (e1780 q)*(e2 q)*(e1 q)+
      (e1780 q)*(e1 q)*(e2 q)+
      (e1781 q)*(e1 q)*(e1 q)
    dsimp only [e1,e2,e1780,e1781]
    ring
theorem sinMatrix_nonneg (q : ℝ) (X t v : Fin 4→ℝ) (ω : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hp : ∀ y,0≤responseQuad X t v ω y) :
    0≤responsePair (sinMatrix q 2) X t v ω := by
  rw [sinMatrix_representation]
  apply responsePair_rankTwo_nonneg
  · exact s1_response1_lead q hq
  · have h := s1_response1_det q hq
    dsimp only [e1,e2,e1780,e1781,e1782,e1784,e1785] at h ⊢
    nlinarith only [h]
  · exact hp

end KuramotoCore.QuarterKernel.RootMass1.Critical
#print axioms KuramotoCore.QuarterKernel.RootMass1.Critical.cosMatrix_representation
#print axioms KuramotoCore.QuarterKernel.RootMass1.Critical.sinMatrix_representation
#print axioms KuramotoCore.QuarterKernel.RootMass1.Critical.cosMatrix_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass1.Critical.sinMatrix_nonneg
