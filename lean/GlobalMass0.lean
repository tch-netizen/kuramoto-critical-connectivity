import GlobalMass0Vertex0
import GlobalMass0Vertex1
import GlobalMass0Vertex2
import GlobalMass0Vertex3
import QuarterGlobalCertificate

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.GlobalMass0

noncomputable def massVertices : Fin 4→Fin 4→ℝ := ![![(153/500),(347/1500),(347/1500),(347/1500)],![(153/500),(97/500),(153/500),(97/500)],![(653/2500),(653/2500),(653/2500),(541/2500)],![(1/4),(1/4),(1/4),(1/4)]]
noncomputable def lowerVertices : Fin 4→Fin 4→ℝ := ![![(97/500),(347/1500),(347/1500),(347/1500)],![(97/500),(1/4),(97/500),(1/4)],![(541/2500),(541/2500),(541/2500),(597/2500)],![(111/500),(111/500),(111/500),(111/500)]]
noncomputable def upperVertices : Fin 4→Fin 4→ℝ := ![![(347/1500),(347/1500),(347/1500),(347/1500)],![(97/500),(153/500),(97/500),(153/500)],![(541/2500),(653/2500),(541/2500),(653/2500)],![(1/4),(1/4),(1/4),(1/4)]]
noncomputable def eta : Fin 4→Fin 4→ℝ := ![![0,0,(311671/20000),(133/12500)],![0,0,(9767/50000),(2589/100000)],![0,0,(1957/10000),(8219/50000)],![(1313/50000),(1847/10000),(21437/100000),(67/2500)]]
noncomputable def remainderGram : Fin 4→Fin 4→Fin 4→ℝ := ![![![0,(-341/50000),(387/25000),(-3751/100000)],![0,(-123/100000),(393/100000),(2037/12500)],![0,0,0,0],![0,(-501/50000),(-1103/100000),(549/100000)]],![![0,(2153/100000),(-1829/100000),(-13/100000)],![0,(29/100000),(93/100000),(5531/100000)],![0,0,0,0],![0,(991/100000),(397/10000),(-27/20000)]],![![0,(-31/25000),(357/100000),(-10119/50000)],![0,(-129/25000),(11227/100000),(701/100000)],![0,0,0,0],![0,(-4379/100000),(-667/50000),(491/100000)]],![![(-253/20000),(1299/50000),(-51/50000),(-9/10000)],![(-3/4000),(-19/100000),(3233/50000),(-239/12500)],![(-7/50000),(7/100000),(141/25000),(4377/20000)],![(-879/50000),(-187/10000),(-207/100000),(-13/50000)]]]
noncomputable def remainderPositive : Fin 4→Fin 4→Fin 4→ℝ := ![![![(2468630238397/2250000000000000),(1399551732273/500000000000000),(64152201408293/7500000000000000),(4640908614187/1500000000000000)],![0,(2952511174007/500000000000000),(22538272034059/312500000000000),(2248203634177/250000000000000)],![0,0,(3163984627333/2500000000000000),(5733531885451/625000000000000)],![0,0,0,(6478222143/4000000000000)]],![![(4982152977101/2250000000000000),(3623964909273/100000000000000),(78013094973711/2500000000000000),(8019148831171/1500000000000000)],![0,(2536887864043/500000000000000),(21674773136673/625000000000000),(6254823025523/250000000000000)],![0,0,(3166753507533/2500000000000000),(1990497369451/625000000000000)],![0,0,0,(99587127411/20000000000000)]],![![(90598358108051/2250000000000000),(103167907398197/500000000000000),(456786170670533/7500000000000000),(34916913695457/500000000000000)],![0,(6511976935807/500000000000000),(6731854007893/625000000000000),(5844228256127/250000000000000)],![0,0,(3163984692633/2500000000000000),(9161853989501/625000000000000)],![0,0,0,(13605454443/4000000000000)]],![![(5174590992101/2250000000000000),(8780420610599/300000000000000),(646418172821341/7500000000000000),(7295694916771/1500000000000000)],![0,(3071247383743/500000000000000),(15641738087583/312500000000000),(5722578225473/250000000000000)],![0,0,(108467191523101/2500000000000000),(56642721298047/625000000000000)],![0,0,0,(39261159659/20000000000000)]]]
noncomputable def scales : Fin 4→ℝ := ![Vertex0.scale,Vertex1.scale,Vertex2.scale,Vertex3.scale]
noncomputable def slopes (X lo hi : Fin 4→ℝ) : Fin 4→Fin 4→ℝ := ![linearSlope (fun _ => 0) Vertex0.beta Vertex0.gamma Vertex0.massCoefficients X lo hi,linearSlope (fun _ => 0) Vertex1.beta Vertex1.gamma Vertex1.massCoefficients X lo hi,linearSlope (fun _ => 0) Vertex2.beta Vertex2.gamma Vertex2.massCoefficients X lo hi,linearSlope (fun _ => 0) Vertex3.beta Vertex3.gamma Vertex3.massCoefficients X lo hi]
def flow (X lo : Fin 4→ℝ) (e : Fin 4) : ℝ :=
  X (edgeLeft e)*X (edgeRight e)-X 0*lo 0

set_option maxHeartbeats 12000000 in
theorem polynomial_identity (r : Fin 4→ℝ) (i : Fin 4) :
    let X := baryField massVertices r
    let lo := baryField lowerVertices r
    let hi := baryField upperVertices r
    (∑ v,r v*slopes X lo hi v i)+((101/100):ℝ)*(∑ v,r v*scales v)*X i+
      (∑ e,eta i e*flow X lo e)+gramPolynomial (remainderGram i) r+
      nonnegativePolynomial (remainderPositive i) r=0 := by
  dsimp
  fin_cases i <;>
    norm_num [baryField,massVertices,lowerVertices,upperVertices,slopes,scales,flow,
      eta,remainderGram,remainderPositive,gramPolynomial,nonnegativePolynomial,
      linearSlope,edgeLeft,edgeRight,Vertex0.beta,Vertex0.gamma,Vertex0.massCoefficients,Vertex0.scale,Vertex1.beta,Vertex1.gamma,Vertex1.massCoefficients,Vertex1.scale,Vertex2.beta,Vertex2.gamma,Vertex2.massCoefficients,Vertex2.scale,Vertex3.beta,Vertex3.gamma,Vertex3.massCoefficients,Vertex3.scale,Fin.sum_univ_succ] <;> simp [Fin.succ] <;> norm_num <;> ring

theorem response_bound (r t z C : Fin 4→ℝ) (ω : ℝ)
    (hr : ∀ v,0≤r v) (hrsum : (∑ v,r v)=1)
    (hflow : ∀ e,0≤flow (baryField massVertices r) (baryField lowerVertices r) e)
    (hf : MomentFeasible (baryField massVertices r) (baryField lowerVertices r)
      (baryField upperVertices r) t z C ω) : ((101/100):ℝ)≤ω := by
  have hscale : ∀ v,(1/2:ℝ)≤scales v := by
    intro v
    fin_cases v
    · exact Vertex0.scale_lower
    · exact Vertex1.scale_lower
    · exact Vertex2.scale_lower
    · exact Vertex3.scale_lower
  have heta : ∀ i e,0≤eta i e := by intro i e; fin_cases i <;> fin_cases e <;> norm_num [eta]
  have hN : ∀ i v w,0≤remainderPositive i v w := by
    intro i v w; fin_cases i <;> fin_cases v <;> fin_cases w <;> norm_num [remainderPositive]
  have hc : ∀ v,0≤scales v*ω+
      ∑ i,slopes (baryField massVertices r) (baryField lowerVertices r)
        (baryField upperVertices r) v i*t i := by
    intro v
    fin_cases v
    · exact Vertex0.vertex_nonneg _ _ _ _ _ _ _ hf
    · exact Vertex1.vertex_nonneg _ _ _ _ _ _ _ hf
    · exact Vertex2.vertex_nonneg _ _ _ _ _ _ _ hf
    · exact Vertex3.vertex_nonneg _ _ _ _ _ _ _ hf
  exact global_quadratic_certificate_bound (baryField massVertices r) t r scales
    (flow (baryField massVertices r) (baryField lowerVertices r))
    (slopes (baryField massVertices r) (baryField lowerVertices r) (baryField upperVertices r))
    eta remainderGram remainderPositive ω (101/100) hf.1 hf.2.2.2.1 hr hrsum
    hscale heta hN hflow hc (polynomial_identity r)

end KuramotoCore.QuarterKernel.GlobalMass0

#print axioms KuramotoCore.QuarterKernel.GlobalMass0.polynomial_identity
#print axioms KuramotoCore.QuarterKernel.GlobalMass0.response_bound

