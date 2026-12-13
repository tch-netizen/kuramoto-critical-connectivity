import RootAlgebraicIntervalsPart0
import S7CriticalDual

namespace KuramotoCore.QuarterKernel.RootCriticalAliases
open RootAlgebraicIntervals

noncomputable def criticalM : ℝ := 2/(7+S7Explicit.canonicalQ)

theorem root_box : (6505691669/10000000000:ℝ)≤S7Explicit.canonicalQ ∧
    S7Explicit.canonicalQ≤(650569167/1000000000:ℝ) := by
  obtain ⟨hl,hu⟩ := S7Algebra.root_rational_bounds S7Explicit.canonicalQ_spec.1
    S7Explicit.canonicalQ_spec.2.2
  exact ⟨hl.le,hu.le⟩

theorem e25_alias : e25 S7Explicit.canonicalQ=criticalV := by
  dsimp [e25,e24,e23,e22,e21,e20,e19,e18,e17,e16,e15,e14,e13,e12,e11,e10,e9,e8,e7,e6,e5,e4,e3,e1,e0,criticalV,S7Corner.wAt]
  congr 1 <;> ring

theorem e27_alias : e27 S7Explicit.canonicalQ=criticalD := by rfl
theorem e29_alias : e29 S7Explicit.canonicalQ=1-criticalD := by
  dsimp [e29,e28,e1]
  rw [e27_alias]
  ring

theorem e50_alias : e50 S7Explicit.canonicalQ=criticalA := by
  dsimp [e50,e49,e48,e47,e46,e45,e44,e43,e42,e41,e40,e39,e38,e37,e36,e35,e19,e1,e0]
  rw [e25_alias]
  dsimp [criticalA,sineDual,fSlope,eSlope]
  ring

theorem e52_alias : e52 S7Explicit.canonicalQ=criticalB := by
  dsimp [e52,e51,e48,e47,e46,e45,e44,e43,e42,e41,e40,e39,e38,e37,e36,e35,e19,e1,e0]
  rw [e25_alias]
  dsimp [criticalB,cosineDual,fSlope,eSlope]
  ring

theorem e53_alias : e53 S7Explicit.canonicalQ=criticalA+criticalB := by
  dsimp [e53]
  rw [e50_alias,e52_alias]

theorem e34_alias : e34 S7Explicit.canonicalQ=S7Explicit.mu0 := by rfl

theorem e71_alias : e71 S7Explicit.canonicalQ=criticalM := by
  have hq7 : 7+S7Explicit.canonicalQ≠0 := by
    have hq := S7Explicit.canonicalQ_spec.1
    positivity
  dsimp [e71,e70,e69,e68,e59,e58,e57,e56,e55,e54,e19,e1]
  rw [e34_alias]
  dsimp [S7Explicit.mu0,S7Algebra.candidateValue,criticalM]
  field_simp [hq7]
  ring

theorem e75_alias : e75 S7Explicit.canonicalQ=criticalM*criticalD := by
  have hq7 : 7+S7Explicit.canonicalQ≠0 := by
    have hq := S7Explicit.canonicalQ_spec.1
    positivity
  dsimp [e75,e74,e73,e72,e59,e58,e57,e56,e55,e54,e19,e1]
  rw [e34_alias]
  dsimp [S7Explicit.mu0,S7Algebra.candidateValue,criticalM,criticalD]
  field_simp [hq7]
  ring

theorem mu_mass_identity : S7Explicit.mu0=criticalM*(1+2*criticalD) := by
  dsimp [S7Explicit.mu0,S7Algebra.candidateValue,criticalM,criticalD]
  field_simp
  ring

theorem critical_curvature_box :
    ((65056/100000:ℝ)≤S7Explicit.canonicalQ ∧ S7Explicit.canonicalQ≤65058/100000) ∧
    ((139827/100000:ℝ)≤criticalV ∧ criticalV≤139829/100000) ∧
    ((140626/100000:ℝ)≤criticalKC ∧ criticalKC≤140628/100000) := by
  have hq := root_box
  have hv := h25 S7Explicit.canonicalQ hq
  have hd := h27 S7Explicit.canonicalQ hq
  rw [e25_alias] at hv
  rw [e27_alias] at hd
  have hvl : (139827/100000:ℝ)≤criticalV := by linarith
  have hvu : criticalV≤(139829/100000:ℝ) := by linarith
  have hdl : (8252845/10000000:ℝ)≤criticalD := by linarith
  have hdu : criticalD≤(8252847/10000000:ℝ) := by linarith
  have hpl := mul_le_mul (show (1747153/10000000:ℝ)≤1-criticalD by linarith)
    hvl (by norm_num : (0:ℝ)≤139827/100000) (by linarith : 0≤1-criticalD)
  have hpu := mul_le_mul (show 1-criticalD≤(1747155/10000000:ℝ) by linarith)
    hvu (by linarith : 0≤criticalV) (by norm_num : (0:ℝ)≤1747155/10000000)
  refine ⟨⟨by linarith,by linarith⟩,⟨hvl,hvu⟩,?_,?_⟩ <;>
    dsimp [criticalKC] <;> nlinarith only [hdl,hdu,hpl,hpu]

theorem critical_curvature_square : 2*criticalKC^2=criticalV^2+2 := by
  have h := s7_root_budgets_zero.2
  change s7SineBudget S7Explicit.canonicalQ criticalV=0 at h
  unfold s7SineBudget at h
  dsimp [criticalKC,criticalD]
  nlinarith only [h]

theorem critical_local_ratio :
    (4+6*criticalV+2*criticalKC+(criticalV^2+2)/criticalKC)/
      ((7+S7Explicit.canonicalQ)*(criticalV+2))=S7Explicit.mu0 := by
  have hk : criticalKC≠0 := ne_of_gt critical_probe_positive.1
  have hdiv : (criticalV^2+2)/criticalKC=2*criticalKC := by
    apply (div_eq_iff hk).mpr
    nlinarith only [critical_curvature_square]
  rw [hdiv]
  dsimp [criticalKC,criticalD,S7Explicit.mu0,S7Algebra.candidateValue]
  have hq7 : 7+S7Explicit.canonicalQ≠0 := by
    have hq := S7Explicit.canonicalQ_spec.1
    positivity
  have hv2 : criticalV+2≠0 := by
    have hv := critical_ranges.2.2.1
    linarith
  field_simp [hq7,hv2]
  ring

end KuramotoCore.QuarterKernel.RootCriticalAliases

#print axioms KuramotoCore.QuarterKernel.RootCriticalAliases.root_box
#print axioms KuramotoCore.QuarterKernel.RootCriticalAliases.e25_alias
#print axioms KuramotoCore.QuarterKernel.RootCriticalAliases.e27_alias
#print axioms KuramotoCore.QuarterKernel.RootCriticalAliases.e29_alias
#print axioms KuramotoCore.QuarterKernel.RootCriticalAliases.e50_alias
#print axioms KuramotoCore.QuarterKernel.RootCriticalAliases.e52_alias
#print axioms KuramotoCore.QuarterKernel.RootCriticalAliases.e53_alias
#print axioms KuramotoCore.QuarterKernel.RootCriticalAliases.e34_alias
#print axioms KuramotoCore.QuarterKernel.RootCriticalAliases.e71_alias
#print axioms KuramotoCore.QuarterKernel.RootCriticalAliases.e75_alias
#print axioms KuramotoCore.QuarterKernel.RootCriticalAliases.mu_mass_identity
#print axioms KuramotoCore.QuarterKernel.RootCriticalAliases.critical_curvature_box
#print axioms KuramotoCore.QuarterKernel.RootCriticalAliases.critical_curvature_square
#print axioms KuramotoCore.QuarterKernel.RootCriticalAliases.critical_local_ratio
