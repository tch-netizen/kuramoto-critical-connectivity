import RootMassData2

namespace KuramotoCore.QuarterKernel.RootMass2.Critical
open RootAlgebraicIntervals

theorem cov0_representation (q : ℝ) (hw : e25 q≠0) :
    cov q 2 0=rankOneMatrix (e3165 q) (![1,e275 q] : Fin 2→ℝ) := by
  funext i j
  fin_cases i <;> fin_cases j
  · change e3165 q=(e3165 q)*1*1
    dsimp only [e1,e2,e275,e3165,e3166,e3167]
    field_simp [hw]
  · change e3164 q=(e3165 q)*1*(e275 q)
    dsimp only [e1,e2,e275,e3165,e3166,e3167]
    field_simp [hw]
  · change e3164 q=(e3165 q)*(e275 q)*1
    dsimp only [e1,e2,e275,e3165,e3166,e3167]
    field_simp [hw]
  · change e3167 q=(e3165 q)*(e275 q)*(e275 q)
    dsimp only [e1,e2,e275,e3165,e3166,e3167]
theorem cov0_nonneg (q : ℝ) (X t z C : Fin 4→ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hp : ∀ y,0≤covarianceQuad X t z C 0 y) :
    0≤covariancePair (cov q 2 0) X t z C 0 := by
  have hw : e25 q≠0 := by
    have h := (h25 q hq).1
    linarith only [h]
  rw [cov0_representation q hw]
  exact covariancePair_rankOne_nonneg _ _ _ _ _ _ _ (s2_cov0_scalar q hq).le hp

theorem cov1_representation (q : ℝ) :
    cov q 2 1=rankTwoMatrix (e3175 q) (e3174 q) (e3176 q)
      (![1,0] : Fin 2→ℝ) (![0,1] : Fin 2→ℝ) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [cov,rankTwoMatrix]

theorem cov1_nonneg (q : ℝ) (X t z C : Fin 4→ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hp : ∀ y,0≤covarianceQuad X t z C 1 y) :
    0≤covariancePair (cov q 2 1) X t z C 1 := by
  rw [cov1_representation]
  apply covariancePair_rankTwo_nonneg
  · exact s2_cov1_lead q
  · have h := s2_cov1_det q hq
    dsimp only [e1,e2,e3175,e3176,e3177,e3178,e3179,e3180] at h ⊢
    nlinarith only [h]
  · exact hp

theorem cov2_representation (q : ℝ) :
    cov q 2 2=rankTwoMatrix (e3185 q) (e3184 q) (e3186 q)
      (![1,0] : Fin 2→ℝ) (![0,1] : Fin 2→ℝ) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [cov,rankTwoMatrix]

theorem cov2_nonneg (q : ℝ) (X t z C : Fin 4→ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hp : ∀ y,0≤covarianceQuad X t z C 2 y) :
    0≤covariancePair (cov q 2 2) X t z C 2 := by
  rw [cov2_representation]
  apply covariancePair_rankTwo_nonneg
  · exact s2_cov2_lead q
  · have h := s2_cov2_det q hq
    dsimp only [e1,e2,e3185,e3186,e3187,e3188,e3189,e3190] at h ⊢
    nlinarith only [h]
  · exact hp

theorem cov3_representation (q : ℝ) (hw : e25 q≠0) :
    cov q 2 3=rankOneMatrix (e3195 q) (![1,e265 q] : Fin 2→ℝ) := by
  funext i j
  fin_cases i <;> fin_cases j
  · change e3195 q=(e3195 q)*1*1
    dsimp only [e1,e2,e15,e265,e3195,e3196,e3197]
    field_simp [hw]
  · change e3194 q=(e3195 q)*1*(e265 q)
    dsimp only [e1,e2,e15,e265,e3195,e3196,e3197]
    field_simp [hw]
  · change e3194 q=(e3195 q)*(e265 q)*1
    dsimp only [e1,e2,e15,e265,e3195,e3196,e3197]
    field_simp [hw]
  · change e3197 q=(e3195 q)*(e265 q)*(e265 q)
    dsimp only [e1,e2,e15,e265,e3195,e3196,e3197]
theorem cov3_nonneg (q : ℝ) (X t z C : Fin 4→ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hp : ∀ y,0≤covarianceQuad X t z C 3 y) :
    0≤covariancePair (cov q 2 3) X t z C 3 := by
  have hw : e25 q≠0 := by
    have h := (h25 q hq).1
    linarith only [h]
  rw [cov3_representation q hw]
  exact covariancePair_rankOne_nonneg _ _ _ _ _ _ _ (s2_cov3_scalar q hq).le hp

end KuramotoCore.QuarterKernel.RootMass2.Critical
#print axioms KuramotoCore.QuarterKernel.RootMass2.Critical.cov0_representation
#print axioms KuramotoCore.QuarterKernel.RootMass2.Critical.cov0_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass2.Critical.cov1_representation
#print axioms KuramotoCore.QuarterKernel.RootMass2.Critical.cov1_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass2.Critical.cov2_representation
#print axioms KuramotoCore.QuarterKernel.RootMass2.Critical.cov2_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass2.Critical.cov3_representation
#print axioms KuramotoCore.QuarterKernel.RootMass2.Critical.cov3_nonneg
