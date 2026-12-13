import GlobalMass2Vertex0
import GlobalMass2Vertex1
import GlobalMass2Vertex2
import GlobalMass2Vertex3
import QuarterGlobalCertificate

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.GlobalMass2

noncomputable def massVertices : Fin 4→Fin 4→ℝ := ![![(153/500),(347/1500),(347/1500),(347/1500)],![(403/1500),(403/1500),(347/1500),(347/1500)],![(653/2500),(653/2500),(541/2500),(653/2500)],![(1/4),(1/4),(1/4),(1/4)]]
noncomputable def lowerVertices : Fin 4→Fin 4→ℝ := ![![(97/500),(347/1500),(347/1500),(347/1500)],![(319/1500),(319/1500),(347/1500),(347/1500)],![(541/2500),(541/2500),(597/2500),(541/2500)],![(111/500),(111/500),(111/500),(111/500)]]
noncomputable def upperVertices : Fin 4→Fin 4→ℝ := ![![(347/1500),(347/1500),(347/1500),(347/1500)],![(347/1500),(347/1500),(347/1500),(347/1500)],![(653/2500),(541/2500),(653/2500),(541/2500)],![(1/4),(1/4),(1/4),(1/4)]]
noncomputable def eta : Fin 4→Fin 4→ℝ := ![![0,(4137/100000),(1515301/100000),0],![0,(751/20000),(6157/20000),0],![(83/1250),(4979/50000),(12187/100000),(7701/100000)],![0,(4087/50000),(2337/25000),0]]
noncomputable def remainderGram : Fin 4→Fin 4→Fin 4→ℝ := ![![![0,(267/25000),(-43/20000),(-213/100000)],![0,(13/10000),(217/12500),(-141/20000)],![(-1/100000),0,0,0],![0,(17/50000),(31/25000),(2367/25000)]],![![0,(153/25000),(-2299/100000),(-1069/100000)],![0,(31/10000),(181/20000),(-993/25000)],![(1/100000),0,0,0],![0,(171/12500),(103/12500),(1379/100000)]],![![(91/100000),(829/100000),(2331/100000),(-20601/100000)],![(69/100000),(4001/50000),(-461/25000),(39/2500)],![(7/12500),(543/50000),(11757/100000),(4341/100000)],![(147/5000),(-117/50000),(-251/100000),(103/20000)]],![![0,(637/100000),(2587/100000),(-313/50000)],![0,(21/100000),(51/50000),(16319/100000)],![(1/100000),0,0,0],![0,(693/50000),(-1191/100000),(39/100000)]]]
noncomputable def remainderPositive : Fin 4→Fin 4→Fin 4→ℝ := ![![![(4213970303431/4500000000000000),(65331369868909/2250000000000000),(750539333783/312500000000000),(11347653680689/1500000000000000)],![0,(2391885667249/1500000000000000),(14894952003763/1875000000000000),(27821678289413/1500000000000000)],![0,0,(3170852500701/2500000000000000),(6901508220113/2500000000000000)],![0,0,0,(277803103/125000000000)]],![![(9420303625423/4500000000000000),(14641915076593/450000000000000),(6736378867843/1875000000000000),(5773864820137/1500000000000000)],![0,(10799833400747/4500000000000000),(271917053137/78125000000000),(5704251704213/1500000000000000)],![0,0,(3161657642401/2500000000000000),(20563104556013/2500000000000000)],![0,0,0,(1034720073/625000000000)]],![![(171574573857023/4500000000000000),(158179270015163/2250000000000000),(12506678803243/156250000000000),(14671668745179/500000000000000)],![0,(36562874462503/4500000000000000),(23317100184921/312500000000000),(58135638883337/1500000000000000)],![0,0,(40108263608397/2500000000000000),(110324689615161/2500000000000000)],![0,0,0,(1117418787/500000000000)]],![![(9551316225623/4500000000000000),(13108883839121/750000000000000),(6560877950993/1875000000000000),(5659967819737/1500000000000000)],![0,(115832237590703/4500000000000000),(33891704284841/625000000000000),(39629371670737/1500000000000000)],![0,0,(3158212488801/2500000000000000),(10593925801413/2500000000000000)],![0,0,0,(256547937/156250000000)]]]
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

end KuramotoCore.QuarterKernel.GlobalMass2

#print axioms KuramotoCore.QuarterKernel.GlobalMass2.polynomial_identity
#print axioms KuramotoCore.QuarterKernel.GlobalMass2.response_bound

