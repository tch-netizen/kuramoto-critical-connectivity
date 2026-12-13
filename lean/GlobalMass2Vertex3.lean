import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.GlobalMass2.Vertex3

noncomputable def beta : Fin 4→ℝ := ![(510681/100000),(53990451949/10000000000),(437289/50000),(55589500599/10000000000)]
noncomputable def gamma : Fin 4→ℝ := ![(1327569/625000000),(103/12500),(286456633/10000000000),(113/12500)]
noncomputable def delta : Fin 4→ℝ := ![(22053/2500000000),(2527/1000000000),(22443/2500000000),(66489/10000000000)]
def sign : Fin 4→ℝ := ![-1,1,1,1]
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-643/20000),(-24503/25000)],![(-2283/100000),(34509/25000)]],![![(-1401/20000),(-91111/100000)],![(-1893/50000),(16857/10000)]],![![(-827/20000),(-20897/12500)],![(-1853/25000),(5829/6250)]],![![(-2223/100000),(-140447/100000)],![(-3201/100000),(97503/100000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(253/25000),(9/100000),(-11/50000),(-1/6250),(8299/12500)],![(1/20000),(-117/6250),(1/20000),0,(229/100000)],![(337/100000),(1/25000),(469/25000),(17/100000),(-19957/20000)],![(1/100000),0,0,(5647/100000),(79/10000)],![(-33/10000),(1/50000),(371/20000),(-1/6250),(101733/100000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(21/2500),(-17/12500),(-33/20000),(-1423/100000),(14951/20000)],![(-11/2000),(-311/100000),(-171/50000),(-2361/100000),(21337/20000)],![(11/50000),(-13/500),(-51/50000),(503/100000),(-3563/25000)],![(17/50000),(-83/100000),(-1/1000),(-181/5000),(-102993/100000)],![(17/100000),(77/50000),(-653/25000),(517/100000),(-7091/50000)]]
noncomputable def massCoefficients : Fin 4→Fin 4→ℝ := ![![(5695668303/5000000000),(9616776581/10000000000),0,(9517147899/10000000000)],![(19059237597/10000000000),(2542705719/2500000000),(521894351/625000000),0],![0,(14215101983/5000000000),(2663298301/2500000000),(27965002973/10000000000)],![(19730368027/10000000000),0,(2188300303/2500000000),(2640349109/2500000000)]]
noncomputable def scale : ℝ := (1250001113/1250000000)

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

end KuramotoCore.QuarterKernel.GlobalMass2.Vertex3

#print axioms KuramotoCore.QuarterKernel.GlobalMass2.Vertex3.parameter_identity
#print axioms KuramotoCore.QuarterKernel.GlobalMass2.Vertex3.vertex_nonneg
#print axioms KuramotoCore.QuarterKernel.GlobalMass2.Vertex3.scale_lower
