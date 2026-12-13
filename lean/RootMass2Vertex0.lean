import RootMassData2
import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass2.Vertex0
open RootAlgebraicIntervals
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-2097/10000000),(-8910373/10000000)],![(-1469/10000000),(12721479/10000000)]],![![(-17989/10000000),(-5399103/10000000)],![(-127/312500),(2986897/1250000)]],![![(-89/400000),(-23918697/10000000)],![(-9867/10000000),(2697141/5000000)]],![![(-1499/10000000),(-12722009/10000000)],![(-2141/10000000),(445523/500000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(549/10000000),0,(1/2000000),(1/1250000),(6508621/10000000)],![0,(-261/2500000),(-1/1000000),(1/10000000),(7/2500000)],![(181/10000000),(-3/10000000),(1431/10000000),(1/625000),(-4902121/5000000)],![0,0,(-1/5000000),(867/500000),(861/10000000)],![(-23/1250000),(-1/2500000),(357/2500000),(9/10000000),(9804701/10000000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(161/5000000),(-121/5000000),(-47/2500000),(-2057/5000000),(7591959/10000000)],![(-273/10000000),(-331/10000000),(-93/2500000),(-463/1000000),(1100477/1250000)],![(1/500000),(-113/10000000),(-1061/5000000),(1627/10000000),(-2278333/10000000)],![(-1/5000000),(-13/10000000),(-11/2000000),(-6231/5000000),(-1577623/2500000)],![(1/2000000),(-1939/10000000),(211/10000000),(1291/10000000),(-2278007/10000000)]]
noncomputable def delta : Fin 4→ℝ := ![(5341503/100000000000000),(2529957/25000000000000),(1031773/50000000000000),(4469871/100000000000000)]
noncomputable def sign : Fin 4→ℝ := ![-1,-1,1,-1]

set_option maxHeartbeats 5000000 in
theorem parameter_identity (q : ℝ) (X lo hi t z C : Fin 4→ℝ) (ω : ℝ) :
    certificateValue X lo hi (fun _ => 0) (beta q 0) (gamma q 0)
      covGram delta sign cosGram sinGram t z C ω=
      scales q 0*ω+∑ i,linearSlope (fun _ => 0) (beta q 0) (gamma q 0)
        (massCoefficients q 0) X lo hi i*t i := by
  have hd : ∀ i,0≤delta i := by intro i; fin_cases i <;> norm_num [delta]
  simp only [certificateValue]
  simp_rw [abs_of_nonneg (hd _)]
  norm_num [covarianceQuad,responseQuad,cosineMoment,sineMoment,edgeLeft,edgeRight,
    linearSlope,massCoefficients,beta,gamma,covGram,delta,sign,cosGram,sinGram,
    scales,e2,e3004,e3006,e3007,e3009,e3010,e3012,e3013,e3015,e3046,e3047,e3048,e3049,e3050,e3051,e3052,e3053,e3054,e3055,e3056,e3057,Fin.sum_univ_succ]
  simp [Fin.succ]
  norm_num
  ring

theorem vertex_nonneg (q : ℝ) (X lo hi t z C : Fin 4→ℝ) (ω : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hf : MomentFeasible X lo hi t z C ω) :
    0≤scales q 0*ω+∑ i,linearSlope (fun _ => 0) (beta q 0) (gamma q 0)
      (massCoefficients q 0) X lo hi i*t i := by
  have h := certificateValue_nonneg X lo hi (fun _ => 0) (beta q 0) (gamma q 0)
    covGram delta sign cosGram sinGram t z C ω (fun _ => le_rfl)
    (beta_nonneg q hq 0) (gamma_nonneg q 0) hf
  rw [parameter_identity] at h
  exact h

end KuramotoCore.QuarterKernel.RootMass2.Vertex0
#print axioms KuramotoCore.QuarterKernel.RootMass2.Vertex0.parameter_identity
#print axioms KuramotoCore.QuarterKernel.RootMass2.Vertex0.vertex_nonneg
