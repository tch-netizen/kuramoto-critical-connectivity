import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.GlobalMass2.Vertex2

noncomputable def beta : Fin 4→ℝ := ![(11634747031/2500000000),(66597/12500),(23841232823/2500000000),(54424853707/10000000000)]
noncomputable def gamma : Fin 4→ℝ := ![0,(387601769/10000000000),(6313/25000),(5219/100000)]
noncomputable def delta : Fin 4→ℝ := ![(197/625000000),(12857/10000000000),(15773/2000000000),(41531/10000000000)]
def sign : Fin 4→ℝ := ![-1,-1,-1,-1]
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-1/25000),(-48113/50000)],![(-3/100000),(16827/12500)]],![![(-16863/100000),(-2406/3125)],![(-1743/25000),(18621/10000)]],![![(-8579/100000),(-181909/100000)],![(-18827/100000),(82887/100000)]],![![0,(-134617/100000)],![0,(3849/4000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![0,0,0,(53/20000),(-70979/100000)],![0,(-1/100000),0,0,0],![0,0,(1/100000),(-47/12500),(100579/100000)],![0,0,0,(-9479/50000),(-4983/100000)],![0,0,(1/100000),(47/12500),(-100579/100000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![0,0,0,(-1299/25000),(-70249/100000)],![0,0,0,(-917/12500),(-3967/4000)],![0,(-1/100000),(-1/100000),(1247/100000),(2107/12500)],![0,0,0,(-3161/25000),(17947/20000)],![0,(1/100000),(-1/100000),(1247/100000),(2107/12500)]]
noncomputable def massCoefficients : Fin 4→Fin 4→ℝ := ![![(4944748761/5000000000),(2314861561/2500000000),0,(2314823039/2500000000)],![(18121470617/10000000000),(2080391273/2000000000),(621214169/1000000000),0],![0,(34722785741/10000000000),(4298238507/5000000000),(33164562387/10000000000)],![(906088911/500000000),0,(7224789563/10000000000),(2080391273/2000000000)]]
noncomputable def scale : ℝ := (10000009083/10000000000)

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

end KuramotoCore.QuarterKernel.GlobalMass2.Vertex2

#print axioms KuramotoCore.QuarterKernel.GlobalMass2.Vertex2.parameter_identity
#print axioms KuramotoCore.QuarterKernel.GlobalMass2.Vertex2.vertex_nonneg
#print axioms KuramotoCore.QuarterKernel.GlobalMass2.Vertex2.scale_lower
