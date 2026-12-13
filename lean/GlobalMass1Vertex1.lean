import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.GlobalMass1.Vertex1

noncomputable def beta : Fin 4→ℝ := ![(50513469901/10000000000),(1798789399/400000000),(39878111671/5000000000),(70473779191/10000000000)]
noncomputable def gamma : Fin 4→ℝ := ![(6417/100000),(571/50000),(491/1250),(9283/25000)]
noncomputable def delta : Fin 4→ℝ := ![(14967/2000000000),(6437/500000000),(2943/625000000),(89/6250000)]
def sign : Fin 4→ℝ := ![-1,-1,-1,-1]
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-1667/50000),(-118059/100000)],![(-3731/100000),(4219/4000)]],![![(-9529/100000),(-68719/100000)],![(-3703/100000),(88421/50000)]],![![(-7817/25000),(-134909/100000)],![(-32359/100000),(65181/50000)]],![![(-11419/100000),(-149021/100000)],![(-1197/6250),(88851/100000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(291/20000),(19/100000),(999/50000),(-171/3125),(-71717/100000)],![(-61/50000),(-3107/100000),(341/100000),(-537/50000),(-6679/50000)],![(507/50000),(-399/100000),(-1503/50000),(7779/100000),(50049/50000)],![(-3/20000),(17/100000),(-693/6250),(-933/20000),(-15219/50000)],![(-9/100000),(-1/25000),(-239/20000),(713/5000),(-18617/20000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(301/20000),(-21/100000),(-319/10000),(-563/50000),(-17333/25000)],![(-199/20000),(33/10000),(-1021/20000),(-213/12500),(-99501/100000)],![(121/100000),(1489/50000),(269/50000),(33/20000),(10603/100000)],![(43/100000),(-1/50000),(-497/6250),(1081/50000),(91787/100000)],![(1/20000),(-1/50000),(-229/100000),(-2627/12500),(21307/100000)]]
noncomputable def massCoefficients : Fin 4→Fin 4→ℝ := ![![(10119886821/10000000000),(871819867/625000000),0,(1652288341/2000000000)],![(11138970821/10000000000),(10211969281/10000000000),(2406615771/5000000000),0],![0,(31286933913/10000000000),(9563942097/10000000000),(19178173193/10000000000)],![(11168897201/5000000000),0,(18041403013/10000000000),(4882652961/5000000000)]]
noncomputable def scale : ℝ := (10000015929/10000000000)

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

end KuramotoCore.QuarterKernel.GlobalMass1.Vertex1

#print axioms KuramotoCore.QuarterKernel.GlobalMass1.Vertex1.parameter_identity
#print axioms KuramotoCore.QuarterKernel.GlobalMass1.Vertex1.vertex_nonneg
#print axioms KuramotoCore.QuarterKernel.GlobalMass1.Vertex1.scale_lower
