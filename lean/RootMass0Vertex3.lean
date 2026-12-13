import RootMassData0
import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass0.Vertex3
open RootAlgebraicIntervals
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-4441/5000000),(-1075341/1000000)],![(-7829/10000000),(1219959/1000000)]],![![(-17471/10000000),(-4008887/5000000)],![(-1969/2500000),(8892631/5000000)]],![![(-10533/10000000),(-3322861/2000000)],![(-953/500000),(4590683/5000000)]],![![(-63/80000),(-3306463/2500000)],![(-9849/10000000),(10574807/10000000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(-2583/10000000),(-1/2000000),(-33/1250000),(-3/200000),(1304733/2000000)],![(9/10000000),(-2583/5000000),(11/10000000),(-1/10000000),(6281/1000000)],![(-737/10000000),(-11/5000000),(-117/200000),(21/2500000),(-9168887/10000000)],![(-1/2000000),0,(-57/10000000),(461/312500),(59127/2000000)],![(493/5000000),(3/2000000),(-507/1000000),(-51/2000000),(10237353/10000000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(401/2000000),(-279/10000000),(-223/10000000),(-9/25000),(1515807/2000000)],![(-263/2000000),(-89/1250000),(-167/2500000),(-1253/2000000),(1322143/1250000)],![(59/10000000),(-171/2500000),(-119/156250),(439/5000000),(-553001/5000000)],![(117/10000000),(-153/10000000),(-11/1000000),(-9469/10000000),(-1258893/1250000)],![(43/10000000),(-1857/2500000),(97/1250000),(849/10000000),(-989389/10000000)]]
noncomputable def delta : Fin 4→ℝ := ![(4631779/100000000000000),(3890147/100000000000000),(14541/1562500000000),(6847993/100000000000000)]
noncomputable def sign : Fin 4→ℝ := ![-1,1,-1,-1]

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
    scales,e2,e332,e334,e335,e337,e338,e340,e341,e343,e374,e375,e376,e377,e378,e379,e380,e381,e382,e383,e384,e385,e386,Fin.sum_univ_succ]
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

end KuramotoCore.QuarterKernel.RootMass0.Vertex3
#print axioms KuramotoCore.QuarterKernel.RootMass0.Vertex3.parameter_identity
#print axioms KuramotoCore.QuarterKernel.RootMass0.Vertex3.vertex_nonneg
