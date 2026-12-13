import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.GlobalMass1.Vertex0

noncomputable def beta : Fin 4→ℝ := ![(48050808541/10000000000),(235859/50000),(109949/12500),(23083388077/5000000000)]
noncomputable def gamma : Fin 4→ℝ := ![(83/12500),(777844159/10000000000),(34993801/78125000),(517/10000)]
noncomputable def delta : Fin 4→ℝ := ![(16253/10000000000),(1323/10000000000),(24019/10000000000),(24223/2000000000)]
def sign : Fin 4→ℝ := ![-1,-1,-1,1]
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-2457/50000),(-23987/25000)],![(-1959/50000),(30079/25000)]],![![(-22249/100000),(-4/5)],![(-2167/20000),(164279/100000)]],![![(-1737/25000),(-9711/5000)],![(-20267/100000),(66587/100000)]],![![(-3993/100000),(-121501/100000)],![(-611/12500),(99261/100000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(-1011/50000),(-1/25000),(-229/100000),(51/100000),(-31743/50000)],![(1/25000),(-179/6250),(-11/100000),0,(-27/100000)],![(-137/25000),(3/100000),(-947/25000),(-79/100000),(24627/25000)],![(-1/100000),0,(3/100000),(25223/100000),(43/5000)],![(363/50000),(3/50000),(-3499/100000),(103/100000),(-41/40)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(-731/50000),(-269/50000),(-83/20000),(-6611/100000),(-15387/20000)],![(1179/100000),(-947/100000),(-677/100000),(-7999/100000),(-46581/50000)],![(-11/20000),(-111/10000),(-1241/25000),(449/20000),(157/625)],![0,(-7/25000),(-9/100000),(-10863/50000),(2493/4000)],![(-59/100000),(-287/6250),(347/25000),(63/3125),(21781/100000)]]
noncomputable def massCoefficients : Fin 4→Fin 4→ℝ := ![![(4377045393/5000000000),(9230182353/10000000000),0,(493837989/500000000)],![(14491306833/10000000000),(1297551551/1250000000),(1723754831/2500000000),0],![0,(27104988389/10000000000),(998672981/2000000000),(37769707123/10000000000)],![(2955711633/2000000000),0,(4844603877/10000000000),(2755130857/2500000000)]]
noncomputable def scale : ℝ := (9999914397/10000000000)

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

end KuramotoCore.QuarterKernel.GlobalMass1.Vertex0

#print axioms KuramotoCore.QuarterKernel.GlobalMass1.Vertex0.parameter_identity
#print axioms KuramotoCore.QuarterKernel.GlobalMass1.Vertex0.vertex_nonneg
#print axioms KuramotoCore.QuarterKernel.GlobalMass1.Vertex0.scale_lower
