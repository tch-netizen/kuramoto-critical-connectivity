import QuarterMomentRegion

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.GlobalMass0.Vertex0

noncomputable def beta : Fin 4→ℝ := ![(24396909231/5000000000),(22702194889/5000000000),(222293/25000),(1804511987/400000000)]
noncomputable def gamma : Fin 4→ℝ := ![(621/100000),(38/625),(277247699/625000000),(2773/50000)]
noncomputable def delta : Fin 4→ℝ := ![(99989/10000000000),(45397/5000000000),(21399/5000000000),(157267/10000000000)]
def sign : Fin 4→ℝ := ![-1,1,1,1]
noncomputable def covGram : Fin 4→Fin 2→Fin 2→ℝ := ![![![(-4457/100000),(-20041/20000)],![(-3833/100000),(116493/100000)]],![![(-20743/100000),(-18419/25000)],![(-8821/100000),(173257/100000)]],![![(-1473/20000),(-189339/100000)],![(-20131/100000),(17319/25000)]],![![(-3879/100000),(-58791/50000)],![(-91/2000),(50119/50000)]]]
noncomputable def cosGram : Fin 5→Fin 5→ℝ := ![![(211/12500),(-19/100000),(51/100000),(1/500),(-62769/100000)],![(-9/50000),(-2439/100000),(-1/100000),0,(-37/12500)],![(537/100000),(-9/100000),(-3301/100000),(-319/100000),(50493/50000)],![0,0,(-1/100000),(-25151/100000),(-3117/100000)],![(-509/100000),(1/10000),(-3311/100000),(33/10000),(-10163/10000)]]
noncomputable def sinGram : Fin 5→Fin 5→ℝ := ![![(-1217/100000),(-23/4000),(189/100000),(-803/12500),(-1551/2000)],![(201/20000),(-497/50000),(21/6250),(-1893/25000),(-45793/50000)],![(-51/100000),(-1959/50000),(-2161/100000),(387/20000),(11627/50000)],![0,(-1/12500),(13/100000),(-2613/12500),(1916/3125)],![(-13/25000),(-1929/100000),(2079/50000),(987/50000),(11401/50000)]]
noncomputable def massCoefficients : Fin 4→Fin 4→ℝ := ![![(8453478199/10000000000),(10061006863/10000000000),0,(10068516411/10000000000)],![(13585410927/10000000000),(2154794999/2000000000),(5858515819/10000000000),0],![0,(7523972221/2500000000),(1209606821/2500000000),(1121985717/312500000)],![(1730091329/1250000000),0,(1040892827/2000000000),(10884828291/10000000000)]]
noncomputable def scale : ℝ := (4999978689/5000000000)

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

end KuramotoCore.QuarterKernel.GlobalMass0.Vertex0

#print axioms KuramotoCore.QuarterKernel.GlobalMass0.Vertex0.parameter_identity
#print axioms KuramotoCore.QuarterKernel.GlobalMass0.Vertex0.vertex_nonneg
#print axioms KuramotoCore.QuarterKernel.GlobalMass0.Vertex0.scale_lower
