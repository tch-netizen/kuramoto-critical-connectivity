import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.GlobalMass0.Vertex2

noncomputable def beta : Fin 4→ℝ := ![(1144746777/200000000),(930770219/200000000),(65796100251/10000000000),(67971593113/10000000000)]
noncomputable def gamma : Fin 4→ℝ := ![(4521/50000),0,(24143/100000),(5153/20000)]
noncomputable def delta : Fin 4→ℝ := ![(8079/10000000000),(8079/10000000000),(11653/1250000000),(1593/156250000)]
def sign : Fin 4→ℝ := ![-1,-1,-1,-1]
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-1/100000),(-134617/100000)],![(-1/100000),(3849/4000)]],![![(-1/100000),(-3849/4000)],![(-1/100000),(134617/100000)]],![![(-25719/100000),(-126657/100000)],![(-12551/50000),(64887/50000)]],![![(-13681/100000),(-2949/2000)],![(-2627/12500),(19197/20000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![0,0,0,(-1309/20000),(-8767/12500)],![0,(-1/100000),(1/100000),(-157/10000),(-16829/100000)],![0,0,0,(9241/100000),(19803/20000)],![0,0,(1/100000),(-157/10000),(-16829/100000)],![0,0,0,(15167/100000),(-47037/50000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![0,0,0,(-983/100000),(-70973/100000)],![0,0,(-1/100000),(-697/50000),(-10057/10000)],![0,0,0,0,0],![0,0,(-1/100000),(697/50000),(10057/10000)],![0,0,0,(-12581/50000),(2783/20000)]]
noncomputable def massCoefficients : Fin 4→Fin 4→ℝ := ![![(260048707/250000000),(18121744769/10000000000),0,(9654894433/10000000000)],![(1851851741/2000000000),(4944683153/5000000000),(1851851741/2000000000),0],![0,(18121744769/10000000000),(10401948279/10000000000),(8351777917/5000000000)],![(21928774213/10000000000),0,(1091968419/625000000),(4953354417/5000000000)]]
noncomputable def scale : ℝ := (10000028539/10000000000)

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

end KuramotoCore.QuarterKernel.GlobalMass0.Vertex2

#print axioms KuramotoCore.QuarterKernel.GlobalMass0.Vertex2.parameter_identity
#print axioms KuramotoCore.QuarterKernel.GlobalMass0.Vertex2.vertex_nonneg
#print axioms KuramotoCore.QuarterKernel.GlobalMass0.Vertex2.scale_lower
