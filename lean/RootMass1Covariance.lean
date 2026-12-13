import RootMassData1

namespace KuramotoCore.QuarterKernel.RootMass1.Critical
open RootAlgebraicIntervals

theorem cov0_representation (q : ℝ) (hw : e25 q≠0) :
    cov q 2 0=rankOneMatrix (e266 q) (![1,e265 q] : Fin 2→ℝ) := by
  funext i j
  fin_cases i <;> fin_cases j
  · change e266 q=(e266 q)*1*1
    dsimp only [e1,e2,e15,e265,e266,e267,e268]
    field_simp [hw]
  · change e264 q=(e266 q)*1*(e265 q)
    dsimp only [e1,e2,e15,e265,e266,e267,e268]
    field_simp [hw]
  · change e264 q=(e266 q)*(e265 q)*1
    dsimp only [e1,e2,e15,e265,e266,e267,e268]
    field_simp [hw]
  · change e268 q=(e266 q)*(e265 q)*(e265 q)
    dsimp only [e1,e2,e15,e265,e266,e267,e268]
theorem cov0_nonneg (q : ℝ) (X t z C : Fin 4→ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hp : ∀ y,0≤covarianceQuad X t z C 0 y) :
    0≤covariancePair (cov q 2 0) X t z C 0 := by
  have hw : e25 q≠0 := by
    have h := (h25 q hq).1
    linarith only [h]
  rw [cov0_representation q hw]
  exact covariancePair_rankOne_nonneg _ _ _ _ _ _ _ (s1_cov0_scalar q hq).le hp

theorem cov1_representation (q : ℝ) (hw : e25 q≠0) :
    cov q 2 1=rankOneMatrix (e276 q) (![1,e275 q] : Fin 2→ℝ) := by
  funext i j
  fin_cases i <;> fin_cases j
  · change e276 q=(e276 q)*1*1
    dsimp only [e1,e2,e275,e276,e277,e278]
    field_simp [hw]
  · change e274 q=(e276 q)*1*(e275 q)
    dsimp only [e1,e2,e275,e276,e277,e278]
    field_simp [hw]
  · change e274 q=(e276 q)*(e275 q)*1
    dsimp only [e1,e2,e275,e276,e277,e278]
    field_simp [hw]
  · change e278 q=(e276 q)*(e275 q)*(e275 q)
    dsimp only [e1,e2,e275,e276,e277,e278]
theorem cov1_nonneg (q : ℝ) (X t z C : Fin 4→ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hp : ∀ y,0≤covarianceQuad X t z C 1 y) :
    0≤covariancePair (cov q 2 1) X t z C 1 := by
  have hw : e25 q≠0 := by
    have h := (h25 q hq).1
    linarith only [h]
  rw [cov1_representation q hw]
  exact covariancePair_rankOne_nonneg _ _ _ _ _ _ _ (s1_cov1_scalar q hq).le hp

theorem cov2_representation (q : ℝ) :
    cov q 2 2=rankTwoMatrix (e1800 q) (e1799 q) (e1801 q)
      (![1,0] : Fin 2→ℝ) (![0,1] : Fin 2→ℝ) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [cov,rankTwoMatrix]

theorem cov2_nonneg (q : ℝ) (X t z C : Fin 4→ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hp : ∀ y,0≤covarianceQuad X t z C 2 y) :
    0≤covariancePair (cov q 2 2) X t z C 2 := by
  rw [cov2_representation]
  apply covariancePair_rankTwo_nonneg
  · exact s1_cov2_lead q
  · have h := s1_cov2_det q hq
    dsimp only [e1,e2,e1800,e1801,e1802,e1803,e1804,e1805] at h ⊢
    nlinarith only [h]
  · exact hp

theorem cov3_representation (q : ℝ) :
    cov q 2 3=rankTwoMatrix (e1809 q) (e1808 q) (e1810 q)
      (![1,0] : Fin 2→ℝ) (![0,1] : Fin 2→ℝ) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [cov,rankTwoMatrix]

theorem cov3_nonneg (q : ℝ) (X t z C : Fin 4→ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hp : ∀ y,0≤covarianceQuad X t z C 3 y) :
    0≤covariancePair (cov q 2 3) X t z C 3 := by
  rw [cov3_representation]
  apply covariancePair_rankTwo_nonneg
  · exact s1_cov3_lead q
  · have h := s1_cov3_det q hq
    dsimp only [e1,e2,e1809,e1810,e1811,e1812,e1813,e1814] at h ⊢
    nlinarith only [h]
  · exact hp

end KuramotoCore.QuarterKernel.RootMass1.Critical
#print axioms KuramotoCore.QuarterKernel.RootMass1.Critical.cov0_representation
#print axioms KuramotoCore.QuarterKernel.RootMass1.Critical.cov0_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass1.Critical.cov1_representation
#print axioms KuramotoCore.QuarterKernel.RootMass1.Critical.cov1_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass1.Critical.cov2_representation
#print axioms KuramotoCore.QuarterKernel.RootMass1.Critical.cov2_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass1.Critical.cov3_representation
#print axioms KuramotoCore.QuarterKernel.RootMass1.Critical.cov3_nonneg
