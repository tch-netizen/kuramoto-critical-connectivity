import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.GlobalMass2.Vertex0

noncomputable def beta : Fin 4→ℝ := ![(21877019683/5000000000),(46162525843/10000000000),(51865907461/5000000000),(11483965731/2500000000)]
noncomputable def gamma : Fin 4→ℝ := ![(43/20000),(1467/50000),(33059/100000),(7/250)]
noncomputable def delta : Fin 4→ℝ := ![(56123/5000000000),(5039/1000000000),(80491/10000000000),(69471/10000000000)]
def sign : Fin 4→ℝ := ![-1,-1,1,1]
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-3087/100000),(-5649/6250)],![(-2201/100000),(15849/12500)]],![![(-15639/100000),(-63971/100000)],![(-2541/50000),(19687/10000)]],![![(-4569/100000),(-52147/25000)],![(-15587/100000),(3057/5000)]],![![(-2233/100000),(-6349/5000)],![(-1559/50000),(45473/50000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(-1173/100000),(1/100000),(-29/100000),(-97/100000),(-12991/20000)],![(1/100000),(1703/100000),(1/100000),0,(13/100000)],![(-189/50000),(1/100000),(-537/25000),(73/50000),(24491/25000)],![0,0,0,(10659/50000),(-329/20000)],![(399/100000),0,(-2121/100000),(-147/100000),(-98327/100000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(-169/20000),(-9/2500),(-29/20000),(-5491/100000),(-75819/100000)],![(697/100000),(-631/100000),(-119/50000),(-163/2500),(-89459/100000)],![(-17/50000),(-299/25000),(-673/25000),(861/50000),(5671/25000)],![(-1/50000),(-1/10000),(-3/50000),(-8807/50000),(30499/50000)],![(-37/100000),(-641/25000),(267/20000),(1641/100000),(10909/50000)]]
noncomputable def massCoefficients : Fin 4→Fin 4→ℝ := ![![(321970563/400000000),(8178909271/10000000000),0,(8280966311/10000000000)],![(16081167911/10000000000),(10127930977/10000000000),(271057347/625000000),0],![0,(19391837007/5000000000),(4488172289/10000000000),(10882477499/2500000000)],![(100806101/62500000),0,(199056733/500000000),(406398163/400000000)]]
noncomputable def scale : ℝ := (10000074697/10000000000)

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

end KuramotoCore.QuarterKernel.GlobalMass2.Vertex0

#print axioms KuramotoCore.QuarterKernel.GlobalMass2.Vertex0.parameter_identity
#print axioms KuramotoCore.QuarterKernel.GlobalMass2.Vertex0.vertex_nonneg
#print axioms KuramotoCore.QuarterKernel.GlobalMass2.Vertex0.scale_lower
