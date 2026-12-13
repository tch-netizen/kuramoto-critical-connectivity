import GlobalMass1Vertex0
import GlobalMass1Vertex1
import GlobalMass1Vertex2
import GlobalMass1Vertex3
import QuarterGlobalCertificate

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.GlobalMass1

noncomputable def massVertices : Fin 4→Fin 4→ℝ := ![![(153/500),(347/1500),(347/1500),(347/1500)],![(403/1500),(403/1500),(347/1500),(347/1500)],![(653/2500),(653/2500),(653/2500),(541/2500)],![(1/4),(1/4),(1/4),(1/4)]]
noncomputable def lowerVertices : Fin 4→Fin 4→ℝ := ![![(97/500),(347/1500),(347/1500),(347/1500)],![(319/1500),(319/1500),(347/1500),(347/1500)],![(541/2500),(541/2500),(541/2500),(597/2500)],![(111/500),(111/500),(111/500),(111/500)]]
noncomputable def upperVertices : Fin 4→Fin 4→ℝ := ![![(347/1500),(347/1500),(347/1500),(347/1500)],![(347/1500),(347/1500),(347/1500),(347/1500)],![(541/2500),(653/2500),(541/2500),(653/2500)],![(1/4),(1/4),(1/4),(1/4)]]
noncomputable def eta : Fin 4→Fin 4→ℝ := ![![0,0,(769003/50000),(91/10000)],![0,0,(123857/100000),(49/3125)],![0,0,(18229/100000),(5643/50000)],![(467/20000),(2247/25000),(12181/100000),(2523/100000)]]
noncomputable def remainderGram : Fin 4→Fin 4→Fin 4→ℝ := ![![![0,(67/6250),(841/50000),(-1/20000)],![0,(1/10000),(-1/12500),(2511/50000)],![(3/100000),0,0,(1/100000)],![0,(1279/100000),(-1409/100000),(-37/100000)]],![![0,(-9/25000),(-23/800),(-159/10000)],![0,(-1733/100000),(153/100000),(-181/50000)],![(-1/100000),0,0,0],![0,(-157/100000),(-519/50000),(87/2000)]],![![0,(-11/25000),(133/50000),(-20307/100000)],![0,(-39/50000),(4169/50000),(653/100000)],![(-1/100000),0,0,0],![0,(-3899/100000),(-169/100000),(217/100000)]],![![(-53/6250),(413/12500),(-567/50000),(-47/100000)],![(-1/6250),(7/20000),(319/12500),(-1153/6250)],![(-19/50000),(279/100000),(14047/100000),(3347/100000)],![(-507/25000),(-1387/100000),(187/100000),(103/100000)]]]
noncomputable def remainderPositive : Fin 4→Fin 4→Fin 4→ℝ := ![![![(5239390310231/4500000000000000),(19612544494949/750000000000000),(18608031503131/625000000000000),(1529118766291/500000000000000)],![0,(15366202937239/4500000000000000),(5256917109701/1875000000000000),(7468379619947/500000000000000)],![0,0,(3172323843393/2500000000000000),(54760972211941/2500000000000000)],![0,0,0,(262940821/156250000000)]],![![(11319734737823/4500000000000000),(31496798100019/2250000000000000),(14690533718557/468750000000000),(9993195506309/1500000000000000)],![0,(6646296759239/4500000000000000),(15502607829763/937500000000000),(2776999149247/500000000000000)],![0,0,(3154976018893/2500000000000000),(7816898343141/2500000000000000)],![0,0,0,(14779003877/5000000000000)]],![![(178996073880523/4500000000000000),(256900063567117/2250000000000000),(34383861344257/468750000000000),(35463188070403/500000000000000)],![0,(4067311672279/500000000000000),(8613024988977/625000000000000),(19620741492903/500000000000000)],![0,0,(3172326115793/2500000000000000),(27566634485841/2500000000000000)],![0,0,0,(564350827/200000000000)]],![![(11432108155423/4500000000000000),(96741743640317/2250000000000000),(9208262139317/625000000000000),(7048026707509/1500000000000000)],![0,(16085988942979/500000000000000),(3128443593053/29296875000000),(21084064379803/500000000000000)],![0,0,(47458836218321/2500000000000000),(99057911191977/2500000000000000)],![0,0,0,(9409629939/5000000000000)]]]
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

end KuramotoCore.QuarterKernel.GlobalMass1

#print axioms KuramotoCore.QuarterKernel.GlobalMass1.polynomial_identity
#print axioms KuramotoCore.QuarterKernel.GlobalMass1.response_bound

