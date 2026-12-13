import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.GlobalMass2.Vertex1

noncomputable def beta : Fin 4→ℝ := ![(8095523847/2000000000),(53148287927/10000000000),(198913/25000),(7513670463/1000000000)]
noncomputable def gamma : Fin 4→ℝ := ![(331/20000),(309/12500),(3581516521/10000000000),(17461/50000)]
noncomputable def delta : Fin 4→ℝ := ![(85941/10000000000),(22529/10000000000),(10971/2000000000),(72409/10000000000)]
def sign : Fin 4→ℝ := ![-1,-1,-1,1]
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-4581/100000),(-52727/50000)],![(-2021/50000),(59753/50000)]],![![(-13013/100000),(-39597/50000)],![(-1187/20000),(173629/100000)]],![![(-7607/25000),(-135503/100000)],![(-7707/25000),(26749/20000)]],![![(-2289/50000),(-163673/100000)],![(-11/100),(1703/2500)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(1757/100000),(-3/50000),(-3761/100000),(-241/25000),(-7439/10000)],![(-123/100000),(-363/10000),(-19/3125),(-81/50000),(-10961/100000)],![(1163/100000),(-373/100000),(3011/50000),(151/10000),(107789/100000)],![(-7/50000),(1/50000),(1071/20000),(-811/6250),(-11727/50000)],![(-43/100000),0,(9213/100000),(123/2000),(-10989/12500)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(-1737/100000),(3/12500),(3909/100000),(-171/50000),(-13311/20000)],![(1179/100000),(439/100000),(6089/100000),(-519/100000),(-45679/50000)],![(-127/100000),(3749/100000),(-741/100000),(49/100000),(11097/100000)],![(-59/100000),(1/50000),(236/3125),(4479/100000),(50009/50000)],![(-19/100000),(-3/100000),(1979/100000),(-7399/50000),(8763/25000)]]
noncomputable def massCoefficients : Fin 4→Fin 4→ℝ := ![![(4259471833/5000000000),(5570808809/5000000000),0,(4761406809/10000000000)],![(14298107741/10000000000),(1474533853/1250000000),(3220525167/5000000000),0],![0,(6036455279/2000000000),(10827840871/10000000000),(2410872631/1250000000)],![(13404940711/5000000000),0,(2354768183/1250000000),(9302763781/10000000000)]]
noncomputable def scale : ℝ := (10000016617/10000000000)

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

end KuramotoCore.QuarterKernel.GlobalMass2.Vertex1

#print axioms KuramotoCore.QuarterKernel.GlobalMass2.Vertex1.parameter_identity
#print axioms KuramotoCore.QuarterKernel.GlobalMass2.Vertex1.vertex_nonneg
#print axioms KuramotoCore.QuarterKernel.GlobalMass2.Vertex1.scale_lower
