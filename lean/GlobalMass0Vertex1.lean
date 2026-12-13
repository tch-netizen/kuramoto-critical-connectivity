import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.GlobalMass0.Vertex1

noncomputable def beta : Fin 4→ℝ := ![(53093408749/10000000000),(2893355177/625000000),(48650351699/5000000000),(2278473527/500000000)]
noncomputable def gamma : Fin 4→ℝ := ![(1489/50000),(4593/100000),(7571/25000),(5979/100000)]
noncomputable def delta : Fin 4→ℝ := ![(23/200000000),(9371/2500000000),(76513/10000000000),(27151/5000000000)]
def sign : Fin 4→ℝ := ![1,-1,-1,-1]
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-9747/100000),(-51453/50000)],![(-1657/20000),(121069/100000)]],![![(-3893/25000),(-47921/50000)],![(-4801/50000),(155429/100000)]],![![(-2211/25000),(-23821/12500)],![(-10043/50000),(8391/10000)]],![![(-813/10000),(-24911/20000)],![(-5223/50000),(24237/25000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(-1847/50000),(11/25000),(-113/25000),(-3/10000),(-1359/2500)],![(39/100000),(5463/100000),(-1/25000),0,(-483/100000)],![(-1113/100000),(7/25000),(789/10000),(-167/100000),(19943/20000)],![(53/100000),(-1/100000),(153/100000),(-3023/25000),(-1131/25000)],![(443/50000),(-11/50000),(8021/100000),(393/100000),(-101061/100000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(-273/10000),(-373/12500),(-57/4000),(-167/25000),(-4187/5000)],![(1033/50000),(-2451/50000),(-553/25000),(-6/625),(-97181/100000)],![(-7/12500),(-4789/100000),(9469/100000),(-7/12500),(697/5000)],![(-127/50000),(-6027/100000),(-4301/100000),(-3681/100000),(50359/50000)],![(-7/10000),(-82/3125),(-827/50000),(11109/100000),(10009/50000)]]
noncomputable def massCoefficients : Fin 4→Fin 4→ℝ := ![![(475416923/500000000),(2136929999/2000000000),0,(4754043961/5000000000)],![(920396571/625000000),(10313527121/10000000000),(73657919/78125000),0],![0,(24250409929/10000000000),(1037926239/1000000000),(36394455473/10000000000)],![(15580099227/10000000000),0,(7444412009/10000000000),(675772393/625000000)]]
noncomputable def scale : ℝ := (10000083981/10000000000)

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

end KuramotoCore.QuarterKernel.GlobalMass0.Vertex1

#print axioms KuramotoCore.QuarterKernel.GlobalMass0.Vertex1.parameter_identity
#print axioms KuramotoCore.QuarterKernel.GlobalMass0.Vertex1.vertex_nonneg
#print axioms KuramotoCore.QuarterKernel.GlobalMass0.Vertex1.scale_lower
