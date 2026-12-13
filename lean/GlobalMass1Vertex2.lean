import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.GlobalMass1.Vertex2

noncomputable def beta : Fin 4→ℝ := ![(25849731943/5000000000),(232691/50000),(64924070661/10000000000),(760793/100000)]
noncomputable def gamma : Fin 4→ℝ := ![(1457/100000),(281157/10000000000),(4159/20000),(13051087/50000000)]
noncomputable def delta : Fin 4→ℝ := ![(25373/5000000000),(6343/1250000000),(28923/10000000000),(15369/5000000000)]
def sign : Fin 4→ℝ := ![-1,-1,-1,1]
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-1/50000),(-67309/50000)],![(-3/100000),(3007/3125)]],![![(-1/50000),(-3007/3125)],![(-1/50000),(67309/50000)]],![![(-26023/100000),(-124453/100000)],![(-11539/50000),(28067/20000)]],![![(-4331/100000),(-171149/100000)],![(-2149/20000),(68989/100000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(1/100000),0,0,(-2131/50000),(-70311/100000)],![0,(-1/50000),(-1/100000),(-1023/100000),(-16871/100000)],![0,0,0,(6017/100000),(99263/100000)],![0,(1/100000),(-1/50000),(-1023/100000),(-16871/100000)],![0,0,0,(5431/50000),(-85751/100000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(-1/100000),0,0,(-379/25000),(-17741/25000)],![0,0,(1/100000),(-2149/100000),(-100557/100000)],![0,(-1/100000),0,0,0],![0,0,(1/100000),(2149/100000),(100557/100000)],![0,0,0,(-14879/100000),(18139/50000)]]
noncomputable def massCoefficients : Fin 4→Fin 4→ℝ := ![![(5201002813/5000000000),(9061028337/5000000000),0,(1218741971/2500000000)],![(9259108931/10000000000),(9889347459/10000000000),(2314777231/2500000000),0],![0,(566314271/312500000),(5201002813/5000000000),(16165774661/10000000000)],![(58621537/20000000),0,(316039613/156250000),(900869497/1000000000)]]
noncomputable def scale : ℝ := (9999988919/10000000000)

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

end KuramotoCore.QuarterKernel.GlobalMass1.Vertex2

#print axioms KuramotoCore.QuarterKernel.GlobalMass1.Vertex2.parameter_identity
#print axioms KuramotoCore.QuarterKernel.GlobalMass1.Vertex2.vertex_nonneg
#print axioms KuramotoCore.QuarterKernel.GlobalMass1.Vertex2.scale_lower
