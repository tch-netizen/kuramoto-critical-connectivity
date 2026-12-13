import RootMassData0
import RootMassData1
import RootMassData2
import RootCriticalAliases
import OrderedMassSimplex

open scoped BigOperators

namespace KuramotoCore.QuarterKernel.RootMassGeometry
open RootAlgebraicIntervals RootCriticalAliases

noncomputable def massVertices : Fin 3 → Fin 4 → Fin 4 → ℝ :=
  ![RootMass0.massVertices S7Explicit.canonicalQ,RootMass1.massVertices S7Explicit.canonicalQ,RootMass2.massVertices S7Explicit.canonicalQ]

noncomputable def lowerVertices : Fin 3 → Fin 4 → Fin 4 → ℝ :=
  ![RootMass0.lowerVertices S7Explicit.canonicalQ,RootMass1.lowerVertices S7Explicit.canonicalQ,RootMass2.lowerVertices S7Explicit.canonicalQ]

noncomputable def upperVertices : Fin 3 → Fin 4 → Fin 4 → ℝ :=
  ![RootMass0.upperVertices S7Explicit.canonicalQ,RootMass1.upperVertices S7Explicit.canonicalQ,RootMass2.upperVertices S7Explicit.canonicalQ]

def smallNeighbor : Fin 4 → Fin 4 := ![3,2,3,2]

def flow (X lo : Fin 4 → ℝ) (e : Fin 4) : ℝ := X (edgeLeft e)*X (edgeRight e)-X 0*lo 0

theorem mass_vertices_eq (s : Fin 3) (v i : Fin 4) :
    massVertices s v i=OrderedMass.massVertex S7Explicit.mu0 s v i := by
  fin_cases s <;> fin_cases v <;> fin_cases i
  · change e55 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*0
    dsimp [e55,e54,e1]
    rw [e34_alias]
    ring
  · change e63 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/3:ℝ)
    dsimp [e63,e62,e61,e60,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e63 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/3:ℝ)
    dsimp [e63,e62,e61,e60,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e63 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/3:ℝ)
    dsimp [e63,e62,e61,e60,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e55 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*0
    dsimp [e55,e54,e1]
    rw [e34_alias]
    ring
  · change e67 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/2:ℝ)
    dsimp [e67,e66,e65,e64,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e55 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*0
    dsimp [e55,e54,e1]
    rw [e34_alias]
    ring
  · change e67 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/2:ℝ)
    dsimp [e67,e66,e65,e64,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e71 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/5:ℝ)
    dsimp [e71,e70,e69,e68,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e71 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/5:ℝ)
    dsimp [e71,e70,e69,e68,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e71 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/5:ℝ)
    dsimp [e71,e70,e69,e68,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e75 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(2/5:ℝ)
    dsimp [e75,e74,e73,e72,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e79 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/4:ℝ)
    dsimp [e79,e78,e77,e76,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e79 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/4:ℝ)
    dsimp [e79,e78,e77,e76,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e79 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/4:ℝ)
    dsimp [e79,e78,e77,e76,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e79 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/4:ℝ)
    dsimp [e79,e78,e77,e76,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e55 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*0
    dsimp [e55,e54,e1]
    rw [e34_alias]
    ring
  · change e63 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/3:ℝ)
    dsimp [e63,e62,e61,e60,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e63 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/3:ℝ)
    dsimp [e63,e62,e61,e60,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e63 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/3:ℝ)
    dsimp [e63,e62,e61,e60,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e1661 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/6:ℝ)
    dsimp [e1661,e1660,e1659,e1658,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e1661 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/6:ℝ)
    dsimp [e1661,e1660,e1659,e1658,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e63 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/3:ℝ)
    dsimp [e63,e62,e61,e60,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e63 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/3:ℝ)
    dsimp [e63,e62,e61,e60,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e71 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/5:ℝ)
    dsimp [e71,e70,e69,e68,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e71 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/5:ℝ)
    dsimp [e71,e70,e69,e68,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e71 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/5:ℝ)
    dsimp [e71,e70,e69,e68,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e75 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(2/5:ℝ)
    dsimp [e75,e74,e73,e72,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e79 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/4:ℝ)
    dsimp [e79,e78,e77,e76,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e79 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/4:ℝ)
    dsimp [e79,e78,e77,e76,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e79 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/4:ℝ)
    dsimp [e79,e78,e77,e76,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e79 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/4:ℝ)
    dsimp [e79,e78,e77,e76,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e55 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*0
    dsimp [e55,e54,e1]
    rw [e34_alias]
    ring
  · change e63 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/3:ℝ)
    dsimp [e63,e62,e61,e60,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e63 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/3:ℝ)
    dsimp [e63,e62,e61,e60,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e63 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/3:ℝ)
    dsimp [e63,e62,e61,e60,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e1661 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/6:ℝ)
    dsimp [e1661,e1660,e1659,e1658,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e1661 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/6:ℝ)
    dsimp [e1661,e1660,e1659,e1658,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e63 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/3:ℝ)
    dsimp [e63,e62,e61,e60,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e63 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/3:ℝ)
    dsimp [e63,e62,e61,e60,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e71 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/5:ℝ)
    dsimp [e71,e70,e69,e68,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e71 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/5:ℝ)
    dsimp [e71,e70,e69,e68,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e75 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(2/5:ℝ)
    dsimp [e75,e74,e73,e72,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e71 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/5:ℝ)
    dsimp [e71,e70,e69,e68,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e79 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/4:ℝ)
    dsimp [e79,e78,e77,e76,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e79 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/4:ℝ)
    dsimp [e79,e78,e77,e76,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e79 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/4:ℝ)
    dsimp [e79,e78,e77,e76,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring
  · change e79 S7Explicit.canonicalQ=1-S7Explicit.mu0-(3-4*S7Explicit.mu0)*(1/4:ℝ)
    dsimp [e79,e78,e77,e76,e59,e58,e57,e56,e55,e54,e19,e1]
    rw [e34_alias]
    ring

theorem lower_vertices_eq (s : Fin 3) (v i : Fin 4) :
    lowerVertices s v i=(S7Explicit.mu0-massVertices s v i)/2 := by
  fin_cases s
  · change (e34 S7Explicit.canonicalQ-RootMass0.massVertices S7Explicit.canonicalQ v i)/2=_
    rw [e34_alias]
    rfl
  · change (e34 S7Explicit.canonicalQ-RootMass1.massVertices S7Explicit.canonicalQ v i)/2=_
    rw [e34_alias]
    rfl
  · change (e34 S7Explicit.canonicalQ-RootMass2.massVertices S7Explicit.canonicalQ v i)/2=_
    rw [e34_alias]
    rfl

theorem upper_vertices_eq (s : Fin 3) (v i : Fin 4) :
    upperVertices s v i=massVertices s v (smallNeighbor i) := by
  fin_cases s <;> fin_cases v <;> fin_cases i <;> rfl

theorem bary_mass_eq (s : Fin 3) (r : Fin 4 → ℝ) (i : Fin 4) :
    baryField (massVertices s) r i=∑ v,r v*OrderedMass.massVertex S7Explicit.mu0 s v i := by
  simp only [baryField,mass_vertices_eq]

theorem bary_lower_eq (s : Fin 3) (r : Fin 4 → ℝ) (hr : (∑ v,r v)=1) (i : Fin 4) :
    baryField (lowerVertices s) r i=(S7Explicit.mu0-baryField (massVertices s) r i)/2 := by
  unfold baryField
  simp_rw [lower_vertices_eq]
  have ht (v : Fin 4) : r v*((S7Explicit.mu0-massVertices s v i)/2)=
      (r v*S7Explicit.mu0-r v*massVertices s v i)/2 := by ring
  simp_rw [ht]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_mul,hr,one_mul]

theorem bary_upper_eq (s : Fin 3) (r : Fin 4 → ℝ) (i : Fin 4) :
    baryField (upperVertices s) r i=baryField (massVertices s) r (smallNeighbor i) := by
  simp only [baryField,upper_vertices_eq]

end KuramotoCore.QuarterKernel.RootMassGeometry

#print axioms KuramotoCore.QuarterKernel.RootMassGeometry.mass_vertices_eq
#print axioms KuramotoCore.QuarterKernel.RootMassGeometry.lower_vertices_eq
#print axioms KuramotoCore.QuarterKernel.RootMassGeometry.upper_vertices_eq
#print axioms KuramotoCore.QuarterKernel.RootMassGeometry.bary_mass_eq
#print axioms KuramotoCore.QuarterKernel.RootMassGeometry.bary_lower_eq
#print axioms KuramotoCore.QuarterKernel.RootMassGeometry.bary_upper_eq
