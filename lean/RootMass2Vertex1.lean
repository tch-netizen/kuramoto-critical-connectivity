import RootMassData2
import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass2.Vertex1
open RootAlgebraicIntervals
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-85777/2500000),(-10325027/10000000)],![(-357/12500),(2480809/2000000)]],![![(-788261/10000000),(-3789853/5000000)],![(-328251/10000000),(4550469/2500000)]],![![(-2992381/10000000),(-6978761/5000000)],![(-382907/1250000),(13634581/10000000)]],![![(-39141/1250000),(-8316347/5000000)],![(-800199/10000000),(6508581/10000000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(64953/5000000),(-7467/10000000),(144977/10000000),(139641/5000000),(3747771/5000000)],![(-539/400000),(-33103/1250000),(10809/5000000),(41759/10000000),(1086587/10000000)],![(84771/10000000),(-3063/1000000),(-240787/10000000),(-435203/10000000),(-11040799/10000000)],![(-1817/10000000),(147/2500000),(-835053/10000000),(178969/5000000),(2683439/10000000)],![(-2053/10000000),(223/5000000),(-17181/1000000),(-888857/10000000),(555787/625000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(-31623/2500000),(1967/10000000),(252603/10000000),(-71671/10000000),(-6604237/10000000)],![(42177/5000000),(29261/10000000),(81479/2000000),(-107591/10000000),(-9072867/10000000)],![(-2017/2500000),(34411/1250000),(-44767/10000000),(33/40000),(32069/312500)],![(-1077/2000000),(-3/625000),(98453/2000000),(320339/10000000),(10328377/10000000)],![(-763/5000000),(-7/80000),(40393/5000000),(-1180733/10000000),(4036937/10000000)]]
noncomputable def delta : Fin 4→ℝ := ![(1590893/20000000000000),(10103261/100000000000000),(21051731/100000000000000),(7347943/100000000000000)]
noncomputable def sign : Fin 4→ℝ := ![-1,-1,1,1]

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
    scales,e2,e3059,e3061,e3062,e3064,e3065,e3067,e3068,e3070,e3101,e3102,e3103,e3104,e3105,e3106,e3107,e3108,e3109,e3110,e3111,e3112,e3113,Fin.sum_univ_succ]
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

end KuramotoCore.QuarterKernel.RootMass2.Vertex1
#print axioms KuramotoCore.QuarterKernel.RootMass2.Vertex1.parameter_identity
#print axioms KuramotoCore.QuarterKernel.RootMass2.Vertex1.vertex_nonneg
