import WeightedRootSector0
import WeightedRootSector1
import WeightedRootSector2
import RootResponseBarycentric

open scoped BigOperators
namespace KuramotoCore.QuarterKernel
open RootResponseControl

theorem weighted_root_sector_floor_bound (s : Fin 3) (r t z C : Fin 4→ℝ) (ω δ ε : ℝ)
    (hr : ∀ v,0≤r v) (hrsum : (∑ v,r v)=1)
    (hflow : ∀ e,0≤RootMassGeometry.flow (baryField (RootMassGeometry.massVertices s) r)
      (baryField (RootMassGeometry.lowerVertices s) r) e)
    (hX : ∀ i,baryField (RootMassGeometry.massVertices s) r i≤1)
    (ht : ∀ i,0≤t i)
    (hlo : ∀ i,(baryField (RootMassGeometry.lowerVertices s) r i+δ)*t i≤z i)
    (hhi : ∀ i,z i≤baryField (RootMassGeometry.upperVertices s) r i*t i)
    (hnorm : (∑i,baryField (RootMassGeometry.massVertices s) r i*t i)=1)
    (hcov : ∀ e y,0≤covarianceQuad (baryField (RootMassGeometry.massVertices s) r) t z C e y)
    (hδ : 0≤δ) (hω : 1≤ω)
    (hresponse : -ε≤
      responsePair (cosResponse s r) (baryField (RootMassGeometry.massVertices s) r)
        t (cosineMoment z C) ω+
      responsePair (sinResponse s r) (baryField (RootMassGeometry.massVertices s) r)
        t (sineMoment z C) ω) :
    3*δ≤2*(ω-1)+ε := by
  fin_cases s
  · exact RootMass0.weighted_floor_excess r t z C ω δ ε hr hrsum hflow hX ht hlo hhi
      hnorm hcov hδ hω hresponse
  · exact RootMass1.weighted_floor_excess r t z C ω δ ε hr hrsum hflow hX ht hlo hhi
      hnorm hcov hδ hω hresponse
  · exact RootMass2.weighted_floor_excess r t z C ω δ ε hr hrsum hflow hX ht hlo hhi
      hnorm hcov hδ hω hresponse

/-- One aggregate response inequality controls density for every allowed
weighted parent. Both matrices use the same sector and barycentric weights.
The two individual response forms may be indefinite. -/
theorem weighted_root_density_bound (s : Fin 3) (r X t z C : Fin 4→ℝ) (μ ω ε : ℝ)
    (hr : ∀ v,0≤r v) (hrsum : (∑ v,r v)=1)
    (hrep : baryField (RootMassGeometry.massVertices s) r=X)
    (hflow : ∀e,0≤RootMassGeometry.flow X (fun i => (S7Explicit.mu0-X i)/2) e)
    (hX : ∀ i,X i≤1) (ht : ∀ i,0≤t i)
    (hlo : ∀ i,((μ-X i)/2)*t i≤z i)
    (hhi : ∀ i,z i≤X (RootMassGeometry.smallNeighbor i)*t i)
    (hnorm : (∑i,X i*t i)=1)
    (hcov : ∀ e y,0≤covarianceQuad X t z C e y)
    (hμ : S7Explicit.mu0≤μ) (hω : 1≤ω)
    (hresponse : -ε≤responsePair (cosResponse s r) X t (cosineMoment z C) ω+
      responsePair (sinResponse s r) X t (sineMoment z C) ω) :
    μ≤S7Explicit.mu0+(4/3:ℝ)*(ω-1)+(2/3:ℝ)*ε := by
  have hL : baryField (RootMassGeometry.lowerVertices s) r =
      fun i => (S7Explicit.mu0-X i)/2 := by
    funext i
    rw [RootMassGeometry.bary_lower_eq s r hrsum,hrep]
  have hU : baryField (RootMassGeometry.upperVertices s) r =
      fun i => X (RootMassGeometry.smallNeighbor i) := by
    funext i
    rw [RootMassGeometry.bary_upper_eq,hrep]
  have hh : 3*((μ-S7Explicit.mu0)/2)≤2*(ω-1)+ε := by
    apply weighted_root_sector_floor_bound s r t z C ω _ ε hr hrsum
    · rw [hrep,hL]
      exact hflow
    · rwa [hrep]
    · exact ht
    · rw [hL]
      intro i
      have he : (S7Explicit.mu0-X i)/2+(μ-S7Explicit.mu0)/2=(μ-X i)/2 := by ring
      rw [he]
      exact hlo i
    · rwa [hU]
    · rwa [hrep]
    · rwa [hrep]
    · linarith only [hμ]
    · exact hω
    · rwa [hrep]
  linarith only [hh]

end KuramotoCore.QuarterKernel
#print axioms KuramotoCore.QuarterKernel.weighted_root_sector_floor_bound
#print axioms KuramotoCore.QuarterKernel.weighted_root_density_bound
