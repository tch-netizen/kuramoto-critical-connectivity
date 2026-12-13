import RootMassData1
import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass1.Vertex0
open RootAlgebraicIntervals
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-1439/2500000),(-478929/500000)],![(-4649/10000000),(11859567/10000000)]],![![(-48541/10000000),(-1387957/2000000)],![(-3999/2500000),(21059221/10000000)]],![![(-5997/10000000),(-12883009/5000000)],![(-32361/10000000),(477499/1000000)]],![![(-4671/10000000),(-11998731/10000000)],![(-5653/10000000),(9915053/10000000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(2123/10000000),(7/5000000),(283/10000000),(1193/5000000),(1263691/2000000)],![(-1/1000000),(791/2500000),(3/10000000),(-3/10000000),(-7149/5000000)],![(113/2000000),0,(1117/2500000),(-931/2500000),(-10059011/10000000)],![(-1/5000000),0,(1/5000000),(2199/400000),(-1668421/10000000)],![(-749/10000000),(-1/2500000),(167/400000),(3791/10000000),(5168817/5000000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(1427/10000000),(529/10000000),(-157/2000000),(-3421/2500000),(775093/1000000)],![(-1153/10000000),(117/1250000),(-641/5000000),(-16537/10000000),(2329669/2500000)],![(57/10000000),(-249/10000000),(-1571/2500000),(1017/2000000),(-574861/2000000)],![(1/5000000),(1/10000000),(1/10000000),(-4437/1000000),(-3210489/5000000)],![(3/500000),(709/1250000),(9/10000000),(53/125000),(-596319/2500000)]]
noncomputable def delta : Fin 4→ℝ := ![(735043/50000000000000),(876557/5000000000000),(6095991/100000000000000),(15503901/100000000000000)]
noncomputable def sign : Fin 4→ℝ := ![-1,1,1,1]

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
    scales,e2,e1662,e1664,e1665,e1667,e1668,e1670,e1671,e1673,e1704,e1705,e1706,e1707,e1708,e1709,e1710,e1711,e1712,e1713,e1714,e1715,e1716,Fin.sum_univ_succ]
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

end KuramotoCore.QuarterKernel.RootMass1.Vertex0
#print axioms KuramotoCore.QuarterKernel.RootMass1.Vertex0.parameter_identity
#print axioms KuramotoCore.QuarterKernel.RootMass1.Vertex0.vertex_nonneg
