import RootMassData0
import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass0.Vertex0
open RootAlgebraicIntervals
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-3651/5000000),(-4838681/5000000)],![(-1203/2000000),(11747007/10000000)]],![![(-6507/1000000),(-3020901/5000000)],![(-2143/1250000),(917283/400000)]],![![(-5537/5000000),(-12453957/5000000)],![(-26343/5000000),(5235359/10000000)]],![![(-5971/10000000),(-2368729/2000000)],![(-7297/10000000),(387643/400000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(-1421/5000000),(1/625000),(3/400000),(333/2500000),(3169187/5000000)],![(-11/10000000),(-4591/10000000),(1/2000000),(1/500000),(2133/5000000)],![(-217/2500000),(3/5000000),(811/1250000),(-1883/10000000),(-10144239/10000000)],![(1/2000000),(1/10000000),(-3/10000000),(84413/10000000),(-278317/5000000)],![(227/2500000),(-1/5000000),(1611/2500000),(1917/10000000),(10140369/10000000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(197/1000000),(-1243/10000000),(-43/5000000),(-1323/625000),(7734633/10000000)],![(-807/5000000),(-2183/10000000),(-17/1250000),(-25063/10000000),(4555049/5000000)],![(49/5000000),(-5351/10000000),(-6643/10000000),(3811/5000000),(-1361059/5000000)],![(3/10000000),(-9/5000000),(-1/5000000),(-33593/5000000),(-1284369/2000000)],![(3/312500),(-717/1250000),(1567/2500000),(7221/10000000),(-2584031/10000000)]]
noncomputable def delta : Fin 4→ℝ := ![(524669/20000000000000),(10968059/100000000000000),(9103587/100000000000000),(50129/100000000000000)]
noncomputable def sign : Fin 4→ℝ := ![-1,-1,1,1]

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
    scales,e2,e80,e82,e83,e85,e86,e88,e89,e91,e122,e123,e124,e125,e126,e127,e128,e129,e130,e131,e132,e133,e134,Fin.sum_univ_succ]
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

end KuramotoCore.QuarterKernel.RootMass0.Vertex0
#print axioms KuramotoCore.QuarterKernel.RootMass0.Vertex0.parameter_identity
#print axioms KuramotoCore.QuarterKernel.RootMass0.Vertex0.vertex_nonneg
