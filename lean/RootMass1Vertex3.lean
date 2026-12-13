import RootMassData1
import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass1.Vertex3
open RootAlgebraicIntervals
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-4679/10000000),(-11147593/10000000)],![(-1091/2500000),(11950341/10000000)]],![![(-74/78125),(-7836647/10000000)],![(-4159/10000000),(3569859/2000000)]],![![(-5917/10000000),(-8115273/5000000)],![(-10217/10000000),(9398911/10000000)]],![![(-2131/5000000),(-6755447/5000000)],![(-5479/10000000),(2101709/2000000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(-1419/10000000),(-1/2500000),(-1/5000000),(69/5000000),(3276393/5000000)],![(3/10000000),(2869/10000000),(-9/2000000),(-1/10000000),(118837/10000000)],![(-113/2500000),(39/10000000),(193/625000),(-17/5000000),(-9149563/10000000)],![(-9/10000000),0,(63/10000000),(-3869/5000000),(219007/5000000)],![(101/2000000),(1/2500000),(2761/10000000),(213/10000000),(10228131/10000000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(1151/10000000),(-13/1250000),(-13/1000000),(-71/400000),(472117/625000)],![(-729/10000000),(-311/10000000),(-367/10000000),(-133/400000),(2687479/2500000)],![(27/10000000),(-781/2000000),(-9/1250000),(389/10000000),(-948177/10000000)],![(81/10000000),(-13/2500000),(-17/2000000),(-2493/5000000),(-2503063/2500000)],![(1/400000),(3/312500),(-863/2000000),(107/2500000),(-116251/1250000)]]
noncomputable def delta : Fin 4→ℝ := ![(127263/781250000000),(1045699/100000000000000),(2069709/20000000000000),(14846737/100000000000000)]
noncomputable def sign : Fin 4→ℝ := ![1,-1,1,1]

set_option maxHeartbeats 5000000 in
theorem parameter_identity (q : ℝ) (X lo hi t z C : Fin 4→ℝ) (ω : ℝ) :
    certificateValue X lo hi (fun _ => 0) (beta q 3) (gamma q 3)
      covGram delta sign cosGram sinGram t z C ω=
      scales q 3*ω+∑ i,linearSlope (fun _ => 0) (beta q 3) (gamma q 3)
        (massCoefficients q 3) X lo hi i*t i := by
  have hd : ∀ i,0≤delta i := by intro i; fin_cases i <;> norm_num [delta]
  simp only [certificateValue]
  simp_rw [abs_of_nonneg (hd _)]
  norm_num [covarianceQuad,responseQuad,cosineMoment,sineMoment,edgeLeft,edgeRight,
    linearSlope,massCoefficients,beta,gamma,covGram,delta,sign,cosGram,sinGram,
    scales,e2,e1831,e1833,e1834,e1836,e1837,e1839,e1840,e1842,e1873,e1874,e1875,e1876,e1877,e1878,e1879,e1880,e1881,e1882,e1883,e1884,e1885,Fin.sum_univ_succ]
  simp [Fin.succ]
  norm_num
  ring

theorem vertex_nonneg (q : ℝ) (X lo hi t z C : Fin 4→ℝ) (ω : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hf : MomentFeasible X lo hi t z C ω) :
    0≤scales q 3*ω+∑ i,linearSlope (fun _ => 0) (beta q 3) (gamma q 3)
      (massCoefficients q 3) X lo hi i*t i := by
  have h := certificateValue_nonneg X lo hi (fun _ => 0) (beta q 3) (gamma q 3)
    covGram delta sign cosGram sinGram t z C ω (fun _ => le_rfl)
    (beta_nonneg q hq 3) (gamma_nonneg q 3) hf
  rw [parameter_identity] at h
  exact h

end KuramotoCore.QuarterKernel.RootMass1.Vertex3
#print axioms KuramotoCore.QuarterKernel.RootMass1.Vertex3.parameter_identity
#print axioms KuramotoCore.QuarterKernel.RootMass1.Vertex3.vertex_nonneg
