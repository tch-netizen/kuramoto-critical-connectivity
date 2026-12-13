import RootMassData0
import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass0.Vertex1
open RootAlgebraicIntervals
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-106427/10000000),(-4468549/5000000)],![(-73233/10000000),(3247023/2500000)]],![![(-85771/5000000),(-1166507/1250000)],![(-18357/2000000),(8720637/5000000)]],![![(-38421/5000000),(-2813869/1250000)],![(-110879/5000000),(780039/1000000)]],![![(-34867/5000000),(-6681799/5000000)],![(-113611/10000000),(8202581/10000000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(9679/2500000),(-53/1000000),(-53/125000),(213/2500000),(2682299/5000000)],![(-483/10000000),(-53169/10000000),(-1/200000),(9/10000000),(24341/5000000)],![(5499/5000000),(-291/10000000),(17151/2000000),(-4223/10000000),(-5290249/5000000)],![(-103/2500000),(1/1000000),(1007/10000000),(-157199/10000000),(140599/2000000)],![(-2183/2500000),(9/400000),(5573/625000),(5877/10000000),(2605669/2500000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(-27261/10000000),(6549/2000000),(27061/10000000),(-1051/500000),(527437/625000)],![(2779/1250000),(47847/10000000),(18617/5000000),(-1057/400000),(4634067/5000000)],![(-417/5000000),(2711/312500),(-37423/5000000),(28071/10000000),(-1104831/5000000)],![(-903/5000000),(21061/5000000),(24721/5000000),(-7319/1000000),(-2159393/2000000)],![(-453/5000000),(24963/10000000),(69813/10000000),(10417/1000000),(-73417/250000)]]
noncomputable def delta : Fin 4→ℝ := ![(301761/5000000000000),(1036021/25000000000000),(483007/12500000000000),(7182751/100000000000000)]
noncomputable def sign : Fin 4→ℝ := ![1,1,1,-1]

set_option maxHeartbeats 5000000 in
theorem parameter_identity (q : ℝ) (X lo hi t z C : Fin 4→ℝ) (ω : ℝ) :
    certificateValue X lo hi (fun _ => 0) (beta q 1) (gamma q 1)
      covGram delta sign cosGram sinGram t z C ω=
      scales q 1*ω+∑ i,linearSlope (fun _ => 0) (beta q 1) (gamma q 1)
        (massCoefficients q 1) X lo hi i*t i := by
  have hd : ∀ i,0≤delta i := by intro i; fin_cases i <;> norm_num [delta]
  simp only [certificateValue]
  simp_rw [abs_of_nonneg (hd _)]
  norm_num [covarianceQuad,responseQuad,cosineMoment,sineMoment,edgeLeft,edgeRight,
    linearSlope,massCoefficients,beta,gamma,covGram,delta,sign,cosGram,sinGram,
    scales,e2,e137,e139,e140,e142,e143,e145,e146,e148,e179,e180,e181,e182,e183,e184,e185,e186,e187,e188,e189,e190,e191,Fin.sum_univ_succ]
  simp [Fin.succ]
  norm_num
  ring

theorem vertex_nonneg (q : ℝ) (X lo hi t z C : Fin 4→ℝ) (ω : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hf : MomentFeasible X lo hi t z C ω) :
    0≤scales q 1*ω+∑ i,linearSlope (fun _ => 0) (beta q 1) (gamma q 1)
      (massCoefficients q 1) X lo hi i*t i := by
  have h := certificateValue_nonneg X lo hi (fun _ => 0) (beta q 1) (gamma q 1)
    covGram delta sign cosGram sinGram t z C ω (fun _ => le_rfl)
    (beta_nonneg q hq 1) (gamma_nonneg q 1) hf
  rw [parameter_identity] at h
  exact h

end KuramotoCore.QuarterKernel.RootMass0.Vertex1
#print axioms KuramotoCore.QuarterKernel.RootMass0.Vertex1.parameter_identity
#print axioms KuramotoCore.QuarterKernel.RootMass0.Vertex1.vertex_nonneg
