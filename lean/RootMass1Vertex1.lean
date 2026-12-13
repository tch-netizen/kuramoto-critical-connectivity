import RootMassData1
import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass1.Vertex1
open RootAlgebraicIntervals
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-3859/10000000),(-11981007/10000000)],![(-281/625000),(5142153/5000000)]],![![(-493/400000),(-3178701/5000000)],![(-137/312500),(8936359/5000000)]],![![(-32311/100000),(-2641863/2000000)],![(-3151947/10000000),(6770517/5000000)]],![![(-246441/2500000),(-3879753/2500000)],![(-218347/1250000),(8757899/10000000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(1487/10000000),(-21/10000000),(2199/10000000),(-1731/31250),(-3579487/5000000)],![(-83/5000000),(-3613/10000000),(103/2500000),(-1409/125000),(-182137/1250000)],![(131/1250000),(-271/5000000),(-3309/10000000),(763333/10000000),(123307/125000)],![(-19/10000000),(19/10000000),(-14109/10000000),(-268551/10000000),(-3472231/10000000)],![0,0,(1/10000000),(650587/5000000),(-9677537/10000000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(767/5000000),(-7/2000000),(-4043/10000000),(-6581/500000),(-6958801/10000000)],![(-63/625000),(3/80000),(-1637/2500000),(-23807/1250000),(-2517369/2500000)],![(1/78125),(1687/5000000),(663/10000000),(2523/1250000),(533627/5000000)],![(11/2500000),(-7/10000000),(-10967/10000000),(40827/2500000),(1728357/2000000)],![0,0,(1/10000000),(-975639/5000000),(68329/312500)]]
noncomputable def delta : Fin 4→ℝ := ![(5575543/50000000000000),(410533/10000000000000),(453531/12500000000000),(992573/25000000000000)]
noncomputable def sign : Fin 4→ℝ := ![1,-1,1,1]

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
    scales,e2,e1718,e1720,e1721,e1723,e1724,e1726,e1727,e1729,e1760,e1761,e1762,e1763,e1764,e1765,e1766,e1767,e1768,e1769,e1770,e1771,e1772,Fin.sum_univ_succ]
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

end KuramotoCore.QuarterKernel.RootMass1.Vertex1
#print axioms KuramotoCore.QuarterKernel.RootMass1.Vertex1.parameter_identity
#print axioms KuramotoCore.QuarterKernel.RootMass1.Vertex1.vertex_nonneg
