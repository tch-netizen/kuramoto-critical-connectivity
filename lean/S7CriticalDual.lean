import QuarterS7Dual

namespace KuramotoCore.QuarterKernel

noncomputable def criticalD : ℝ := (1+S7Explicit.canonicalQ)/2
noncomputable def criticalV : ℝ := S7Corner.wAt S7Explicit.canonicalQ
noncomputable def criticalA : ℝ := sineDual S7Explicit.canonicalQ criticalV
noncomputable def criticalB : ℝ := cosineDual S7Explicit.canonicalQ criticalV
noncomputable def criticalKC : ℝ := 2*criticalD-(1-criticalD)*criticalV
noncomputable def criticalK0 : ℝ := 2*(criticalD-(1-criticalD)/criticalV)
noncomputable def criticalK1 : ℝ := (1-criticalD)*criticalV
noncomputable def criticalK2 : ℝ := (1+criticalD)/criticalD
noncomputable def criticalL : ℝ :=
  4*(criticalA*criticalKC+criticalB*criticalK0-criticalB*criticalK1)
noncomputable def criticalLambda : ℝ := criticalL*criticalV/2
noncomputable def criticalBeta : ℝ := 4*criticalB*criticalK0+criticalL/(2*criticalV)
noncomputable def criticalGap : ℝ :=
  criticalB*(1+criticalD)^2/criticalD-(criticalA+criticalB)*criticalD

theorem critical_ranges :
    (4/5:ℝ)<criticalD ∧ criticalD<9/10 ∧
    (139/100:ℝ)<criticalV ∧ criticalV<7/5 := by
  obtain ⟨hq0,hq1,hqP⟩ := S7Explicit.canonicalQ_spec
  obtain ⟨hl,hu⟩ := S7Algebra.root_rational_bounds hq0 hqP
  obtain ⟨_,_,hvl,hvu⟩ := S7Corner.root_corner hq0 hqP
  dsimp [criticalD,criticalV]
  exact ⟨by linarith,by linarith,hvl,hvu⟩

theorem critical_weights : 0<criticalA ∧ 0<criticalB ∧ criticalA<2*criticalB := by
  have hp := root_dual_positive
  obtain ⟨ql,qu⟩ := S7Algebra.root_rational_bounds S7Explicit.canonicalQ_spec.1
    S7Explicit.canonicalQ_spec.2.2
  obtain ⟨_,_,vl,vu⟩ := critical_ranges
  have q2u : S7Explicit.canonicalQ^2 < (53/125:ℝ) := by nlinarith
  have q2v : S7Explicit.canonicalQ^2*criticalV < (371/625:ℝ) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right q2u (by linarith)) (by nlinarith)
  refine ⟨hp.2,hp.1,?_⟩
  dsimp [criticalA,criticalB,sineDual,cosineDual,fSlope,eSlope]
  nlinarith [sq_nonneg (S7Explicit.canonicalQ+1),
    mul_nonneg (sq_nonneg (S7Explicit.canonicalQ+1)) (by linarith : 0≤criticalV)]

theorem critical_probe_positive :
    0<criticalKC ∧ 0<criticalK0 ∧ criticalK1<criticalK0 ∧
    0<criticalLambda ∧ 0<criticalBeta ∧ 0<criticalGap := by
  obtain ⟨dl,du,vl,vu⟩ := critical_ranges
  obtain ⟨ha,hb,hab⟩ := critical_weights
  have hv : 0<criticalV := by linarith
  have hd : 0<criticalD := by linarith
  have hcv : (1-criticalD)*criticalV < (7/25:ℝ) := by
    have := mul_lt_mul_of_pos_right (show 1-criticalD<1/5 by linarith) hv
    nlinarith
  have hdiv : (1-criticalD)/criticalV < (1/5:ℝ) := by
    apply (div_lt_iff₀ hv).mpr
    nlinarith
  have hc : 0<criticalKC := by dsimp [criticalKC]; linarith
  have h0 : 0<criticalK0 := by dsimp [criticalK0]; linarith
  have h10 : criticalK1<criticalK0 := by dsimp [criticalK1,criticalK0]; linarith
  have hL : 0<criticalL := by
    dsimp [criticalL]
    have := mul_pos hb (sub_pos.mpr h10)
    have := mul_pos ha hc
    nlinarith
  have hlam : 0<criticalLambda := by dsimp [criticalLambda]; positivity
  have hbeta : 0<criticalBeta := by dsimp [criticalBeta]; positivity
  have hgap : 0<criticalGap := by
    have hsq : 3*criticalD^2<(1+criticalD)^2 := by nlinarith
    have hprod := mul_lt_mul_of_pos_left hsq hb
    have hab' := mul_lt_mul_of_pos_right hab (sq_pos_of_pos hd)
    dsimp [criticalGap]
    apply sub_pos.mpr
    apply (lt_div_iff₀ hd).mpr
    nlinarith
  exact ⟨hc,h0,h10,hlam,hbeta,hgap⟩

theorem critical_coefficient_zero :
    criticalB*criticalK0^2+criticalLambda/criticalV^2-
      criticalBeta*criticalD=-(criticalA+criticalB) := by
  have hv : criticalV≠0 := ne_of_gt (lt_trans (by norm_num) critical_ranges.2.2.1)
  unfold criticalBeta criticalLambda criticalL criticalK0 criticalK1 criticalKC
    criticalA criticalB criticalD sineDual cosineDual fSlope eSlope
  field_simp
  ring

theorem critical_coefficient_one :
    criticalA*(2*criticalKC^2-8*criticalD*criticalKC)+
      2*criticalB*criticalK1^2+criticalLambda*(1-criticalD)=
      -2*(criticalA+criticalB) := by
  have hv : criticalV≠0 := ne_of_gt (lt_trans (by norm_num) critical_ranges.2.2.1)
  have hzero := critical_coefficient_zero
  have hroot : criticalA*(2*(2*criticalD-(1-criticalD)*criticalV)^2)+
      criticalB*(4*(criticalD*criticalV-(1-criticalD))^2+
        2*(1-criticalD)^2*criticalV^2)=
      (criticalA+criticalB)*(criticalV^2+2) := by
    have hh := root_budget_dual criticalV
    dsimp [criticalA,criticalB,criticalD,criticalV] at *
    unfold s7CosineBudget s7SineBudget at hh
    nlinarith only [hh]
  have hid :
      criticalA*(2*criticalKC^2-8*criticalD*criticalKC)+
        2*criticalB*criticalK1^2+criticalLambda*(1-criticalD)+2*(criticalA+criticalB)=
      -(criticalA*(2*(2*criticalD-(1-criticalD)*criticalV)^2)+
        criticalB*(4*(criticalD*criticalV-(1-criticalD))^2+
          2*(1-criticalD)^2*criticalV^2)-
        (criticalA+criticalB)*(criticalV^2+2))-
      criticalV^2*(criticalB*criticalK0^2+criticalLambda/criticalV^2-
        criticalBeta*criticalD+(criticalA+criticalB)) := by
    unfold criticalBeta criticalLambda criticalL criticalK0 criticalK1 criticalKC
    field_simp [hv]
    ring
  rw [hroot,hzero] at hid
  linarith only [hid]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.critical_ranges
#print axioms KuramotoCore.QuarterKernel.critical_weights
#print axioms KuramotoCore.QuarterKernel.critical_probe_positive
#print axioms KuramotoCore.QuarterKernel.critical_coefficient_zero
#print axioms KuramotoCore.QuarterKernel.critical_coefficient_one
