import GlobalMass0
import GlobalMass1
import GlobalMass2
import OrderedMassSimplex

open scoped BigOperators

namespace KuramotoCore.QuarterKernel.GlobalMassCertificates

noncomputable def massVertices : Fin 3→Fin 4→Fin 4→ℝ :=
  ![GlobalMass0.massVertices,GlobalMass1.massVertices,GlobalMass2.massVertices]
noncomputable def lowerVertices : Fin 3→Fin 4→Fin 4→ℝ :=
  ![GlobalMass0.lowerVertices,GlobalMass1.lowerVertices,GlobalMass2.lowerVertices]
noncomputable def upperVertices : Fin 3→Fin 4→Fin 4→ℝ :=
  ![GlobalMass0.upperVertices,GlobalMass1.upperVertices,GlobalMass2.upperVertices]
def smallNeighbor : Fin 4→Fin 4 := ![3,2,3,2]
def flow (X lo : Fin 4→ℝ) (e : Fin 4) : ℝ :=
  X (edgeLeft e)*X (edgeRight e)-X 0*lo 0

theorem mass_vertices_eq (s : Fin 3) (v i : Fin 4) :
    massVertices s v i=OrderedMass.massVertex (347/500) s v i := by
  fin_cases s <;> fin_cases v <;> fin_cases i <;>
    norm_num [massVertices,GlobalMass0.massVertices,GlobalMass1.massVertices,
      GlobalMass2.massVertices,OrderedMass.massVertex,OrderedMass.deficitVertex]

theorem lower_vertices_eq (s : Fin 3) (v i : Fin 4) :
    lowerVertices s v i=((347/500:ℝ)-massVertices s v i)/2 := by
  fin_cases s <;> fin_cases v <;> fin_cases i <;>
    norm_num [massVertices,lowerVertices,GlobalMass0.massVertices,GlobalMass1.massVertices,
      GlobalMass2.massVertices,GlobalMass0.lowerVertices,GlobalMass1.lowerVertices,
      GlobalMass2.lowerVertices]

theorem upper_vertices_eq (s : Fin 3) (v i : Fin 4) :
    upperVertices s v i=massVertices s v (smallNeighbor i) := by
  fin_cases s <;> fin_cases v <;> fin_cases i <;>
    norm_num [massVertices,upperVertices,smallNeighbor,
      GlobalMass0.massVertices,GlobalMass1.massVertices,GlobalMass2.massVertices,
      GlobalMass0.upperVertices,GlobalMass1.upperVertices,GlobalMass2.upperVertices] <;> simp

theorem bary_mass_eq (s : Fin 3) (r : Fin 4→ℝ) (i : Fin 4) :
    baryField (massVertices s) r i=∑ v,r v*OrderedMass.massVertex (347/500) s v i := by
  simp only [baryField,mass_vertices_eq]

theorem bary_lower_eq (s : Fin 3) (r : Fin 4→ℝ) (hr : (∑ v,r v)=1) (i : Fin 4) :
    baryField (lowerVertices s) r i=((347/500:ℝ)-baryField (massVertices s) r i)/2 := by
  unfold baryField
  simp_rw [lower_vertices_eq]
  simp [Fin.sum_univ_succ] at hr ⊢
  nlinarith only [hr]

theorem bary_upper_eq (s : Fin 3) (r : Fin 4→ℝ) (i : Fin 4) :
    baryField (upperVertices s) r i=baryField (massVertices s) r (smallNeighbor i) := by
  simp only [baryField,upper_vertices_eq]

theorem response_bound (s : Fin 3) (r t z C : Fin 4→ℝ) (ω : ℝ)
    (hr : ∀ v,0≤r v) (hrsum : (∑ v,r v)=1)
    (hflow : ∀ e,0≤flow (baryField (massVertices s) r) (baryField (lowerVertices s) r) e)
    (hf : MomentFeasible (baryField (massVertices s) r) (baryField (lowerVertices s) r)
      (baryField (upperVertices s) r) t z C ω) : (101/100:ℝ)≤ω := by
  fin_cases s
  · exact GlobalMass0.response_bound r t z C ω hr hrsum hflow hf
  · exact GlobalMass1.response_bound r t z C ω hr hrsum hflow hf
  · exact GlobalMass2.response_bound r t z C ω hr hrsum hflow hf

end KuramotoCore.QuarterKernel.GlobalMassCertificates

#print axioms KuramotoCore.QuarterKernel.GlobalMassCertificates.mass_vertices_eq
#print axioms KuramotoCore.QuarterKernel.GlobalMassCertificates.lower_vertices_eq
#print axioms KuramotoCore.QuarterKernel.GlobalMassCertificates.upper_vertices_eq
#print axioms KuramotoCore.QuarterKernel.GlobalMassCertificates.bary_mass_eq
#print axioms KuramotoCore.QuarterKernel.GlobalMassCertificates.bary_lower_eq
#print axioms KuramotoCore.QuarterKernel.GlobalMassCertificates.bary_upper_eq
#print axioms KuramotoCore.QuarterKernel.GlobalMassCertificates.response_bound
