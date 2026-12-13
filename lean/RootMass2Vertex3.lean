import RootMassData2
import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass2.Vertex3
open RootAlgebraicIntervals
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-319/1000000),(-1916907/2000000)],![(-2167/10000000),(14106253/10000000)]],![![(-141/250000),(-1141733/1250000)],![(-47/156250),(8563253/5000000)]],![![(-1497/5000000),(-17125581/10000000)],![(-2807/5000000),(9132799/10000000)]],![![(-1477/10000000),(-14106641/10000000)],![(-87/400000),(9583721/10000000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(-389/5000000),(89/5000000),(221/10000000),(-83/10000000),(1655223/2500000)],![(143/10000000),(1263/10000000),(103/5000000),(-3/2500000),(-497/10000000)],![(-191/10000000),(-49/10000000),(1513/10000000),(-147/10000000),(-10168471/10000000)],![(7/5000000),(-1/5000000),(-21/2500000),(-4441/10000000),(-233/2500000)],![(79/2500000),(-33/2000000),(1369/10000000),(-93/10000000),(10167299/10000000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(133/2500000),(-171/10000000),(19/2000000),(-21/200000),(29977/40000)],![(-87/2500000),(-343/10000000),(-131/10000000),(-1753/10000000),(5295171/5000000)],![(3/625000),(-167/2000000),(-901/5000000),(321/10000000),(-1533501/10000000)],![(23/10000000),(-129/10000000),(1/200000),(-537/2000000),(-103557/100000)],![(-1/1000000),(-3/20000),(1017/10000000),(573/10000000),(-1532623/10000000)]]
noncomputable def delta : Fin 4→ℝ := ![(98397/6250000000000),(116809/20000000000000),(2032153/25000000000000),(1907447/100000000000000)]
noncomputable def sign : Fin 4→ℝ := ![-1,-1,-1,-1]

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
    scales,e2,e3224,e3226,e3227,e3229,e3230,e3232,e3233,e3235,e3266,e3267,e3268,e3269,e3270,e3271,e3272,e3273,e3274,e3275,e3276,e3277,e3278,Fin.sum_univ_succ]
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

end KuramotoCore.QuarterKernel.RootMass2.Vertex3
#print axioms KuramotoCore.QuarterKernel.RootMass2.Vertex3.parameter_identity
#print axioms KuramotoCore.QuarterKernel.RootMass2.Vertex3.vertex_nonneg
