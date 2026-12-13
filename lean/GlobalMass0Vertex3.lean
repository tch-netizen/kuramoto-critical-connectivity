import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.GlobalMass0.Vertex3

noncomputable def beta : Fin 4→ℝ := ![(142719/25000),(1492101787/312500000),(862987/100000),(3307143711/625000000)]
noncomputable def gamma : Fin 4→ℝ := ![(79159029/10000000000),(1269/100000),(320293279/5000000000),(1971/100000)]
noncomputable def delta : Fin 4→ℝ := ![(6973/2500000000),(23921/5000000000),(9257/10000000000),(20881/10000000000)]
def sign : Fin 4→ℝ := ![1,1,1,-1]
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-2387/50000),(-111219/100000)],![(-4347/100000),(61061/50000)]],![![(-8747/100000),(-10771/12500)],![(-563/12500),(167347/100000)]],![![(-5947/100000),(-165619/100000)],![(-2639/25000),(93313/100000)]],![![(-4411/100000),(-6449/5000)],![(-5163/100000),(55093/50000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(99/6250),(-19/100000),(-7/25000),(-57/100000),(4087/6250)],![(-9/50000),(-529/20000),(-1/6250),(-3/100000),(1/125)],![(101/20000),(-23/100000),(77/2500),(57/50000),(-963/1000)],![(-3/50000),(-1/100000),(9/100000),(1559/20000),(121/3125)],![(-527/100000),(11/100000),(573/20000),(-37/25000),(104167/100000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(-57/6250),(-3/50000),(37/100000),(2113/100000),(15121/20000)],![(31/5000),(197/50000),(291/100000),(1591/50000),(53607/50000)],![(-7/12500),(3993/100000),(-667/100000),(-19/10000),(-10507/100000)],![(-7/50000),(-33/50000),(-23/100000),(253/5000),(-12487/12500)],![(-11/25000),(613/100000),(4159/100000),(-243/100000),(-5197/50000)]]
noncomputable def massCoefficients : Fin 4→Fin 4→ℝ := ![![(11513227851/10000000000),(12392484929/10000000000),0,(6083816023/5000000000)],![(2986541437/2000000000),(9410270173/10000000000),(300059283/400000000),0],![0,(28025352267/10000000000),(1260071753/1250000000),(27465029227/10000000000)],![(8327659101/5000000000),0,(4409377181/5000000000),(10985041139/10000000000)]]
noncomputable def scale : ℝ := (10000041057/10000000000)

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

end KuramotoCore.QuarterKernel.GlobalMass0.Vertex3

#print axioms KuramotoCore.QuarterKernel.GlobalMass0.Vertex3.parameter_identity
#print axioms KuramotoCore.QuarterKernel.GlobalMass0.Vertex3.vertex_nonneg
#print axioms KuramotoCore.QuarterKernel.GlobalMass0.Vertex3.scale_lower
