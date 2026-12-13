import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.GlobalMass1.Vertex3

noncomputable def beta : Fin 4→ℝ := ![(28143313931/5000000000),(11660178573/2500000000),(17329656097/2000000000),(54700355859/10000000000)]
noncomputable def gamma : Fin 4→ℝ := ![(597/100000),(793/100000),(1147/25000),(319/20000)]
noncomputable def delta : Fin 4→ℝ := ![(39457/5000000000),(64279/5000000000),(23389/10000000000),(59339/10000000000)]
def sign : Fin 4→ℝ := ![1,-1,-1,1]
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-2029/50000),(-56041/50000)],![(-1879/50000),(30253/25000)]],![![(-887/12500),(-20749/25000)],![(-3453/100000),(85281/50000)]],![![(-1401/25000),(-163257/100000)],![(-9523/100000),(96081/100000)]],![![(-377/10000),(-134067/100000)],![(-477/10000),(105949/100000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(1523/100000),(1/25000),(-247/100000),(-89/100000),(16461/25000)],![(-3/50000),(-543/20000),(-53/100000),(-17/50000),(1367/100000)],![(577/100000),(-47/100000),(2581/100000),(31/25000),(-9479/10000)],![(-3/50000),(-13/100000),(37/100000),(3329/50000),(1571/25000)],![(-441/100000),(-1/12500),(1261/50000),(-117/50000),(103409/100000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(-273/20000),(-3/4000),(-139/100000),(1739/100000),(15043/20000)],![(27/3125),(-273/100000),(-39/10000),(4/125),(6727/6250)],![(-39/100000),(-1701/50000),(11/100000),(-347/100000),(-1869/20000)],![(-11/12500),(-17/50000),(-109/100000),(2393/50000),(-50581/50000)],![(-9/25000),(11/50000),(-77/2000),(-131/25000),(-10783/100000)]]
noncomputable def massCoefficients : Fin 4→Fin 4→ℝ := ![![(725319029/625000000),(6289460501/5000000000),0,(281200071/250000000)],![(7329052811/5000000000),(1818236171/2000000000),(693881779/1000000000),0],![0,(29103447611/10000000000),(2068099203/2000000000),(13342138127/5000000000)],![(2248529091/1250000000),0,(9322269479/10000000000),(10831403011/10000000000)]]
noncomputable def scale : ℝ := (625001833/625000000)

set_option maxHeartbeats 5000000 in
theorem parameter_identity (X lo hi t z C : Fin 4→ℝ) (ω : ℝ) :
    certificateValue X lo hi (fun _ => 0) beta gamma covGram delta sign cosGram sinGram t z C ω=
      scale*ω+∑ i,linearSlope (fun _ => 0) beta gamma massCoefficients X lo hi i*t i := by
  have hd : ∀ i,0≤delta i := by intro i; fin_cases i <;> norm_num [delta]
  simp only [certificateValue]
  simp_rw [abs_of_nonneg (hd _)]
  norm_num [covarianceQuad,responseQuad,cosineMoment,sineMoment,edgeLeft,edgeRight,
    linearSlope,massCoefficients,beta,gamma,covGram,delta,sign,cosGram,sinGram,
    scale,Fin.sum_univ_succ]
  simp [Fin.succ]
  norm_num
  ring

theorem vertex_nonneg (X lo hi t z C : Fin 4→ℝ) (ω : ℝ)
    (hf : MomentFeasible X lo hi t z C ω) :
    0≤scale*ω+∑ i,linearSlope (fun _ => 0) beta gamma massCoefficients X lo hi i*t i := by
  have hb : ∀ i,0≤beta i := by intro i; fin_cases i <;> norm_num [beta]
  have hg : ∀ i,0≤gamma i := by intro i; fin_cases i <;> norm_num [gamma]
  have h := certificateValue_nonneg X lo hi (fun _ => 0) beta gamma covGram delta sign
    cosGram sinGram t z C ω (fun _ => le_rfl) hb hg hf
  rw [parameter_identity] at h
  exact h

theorem scale_lower : (1/2:ℝ)≤scale := by norm_num [scale]

end KuramotoCore.QuarterKernel.GlobalMass1.Vertex3

#print axioms KuramotoCore.QuarterKernel.GlobalMass1.Vertex3.parameter_identity
#print axioms KuramotoCore.QuarterKernel.GlobalMass1.Vertex3.vertex_nonneg
#print axioms KuramotoCore.QuarterKernel.GlobalMass1.Vertex3.scale_lower
