import WeakShiftEstimate
import WeightedRootDensity

open scoped BigOperators
namespace KuramotoCore.QuarterKernel
open RootResponseControl

noncomputable def weakShiftSectorSize (s : Fin 3) : ℝ :=
  let q := S7Explicit.canonicalQ
  ![weakShiftSize (RootMass0.scales q) (RootMass0.beta q) (RootMass0.gamma q)
      (RootMass0.massCoefficients q),
    weakShiftSize (RootMass1.scales q) (RootMass1.beta q) (RootMass1.gamma q)
      (RootMass1.massCoefficients q),
    weakShiftSize (RootMass2.scales q) (RootMass2.beta q) (RootMass2.gamma q)
      (RootMass2.massCoefficients q)] s

noncomputable def weakShiftBound : ℝ := 1+∑s,weakShiftSectorSize s

theorem weakShiftSectorSize_nonneg (s : Fin 3) : 0≤weakShiftSectorSize s := by
  fin_cases s
  · exact weakShiftSize_nonneg (RootMass0.scales _) (RootMass0.beta _) (RootMass0.gamma _)
      (RootMass0.massCoefficients _)
  · exact weakShiftSize_nonneg (RootMass1.scales _) (RootMass1.beta _) (RootMass1.gamma _)
      (RootMass1.massCoefficients _)
  · exact weakShiftSize_nonneg (RootMass2.scales _) (RootMass2.beta _) (RootMass2.gamma _)
      (RootMass2.massCoefficients _)

theorem weakShiftBound_lower : 1≤weakShiftBound :=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun s _=>weakShiftSectorSize_nonneg s))

theorem weakShiftBound_sector (s : Fin 3) : weakShiftSectorSize s≤weakShiftBound := by
  have h : weakShiftSectorSize s≤∑i,weakShiftSectorSize i :=
    Finset.single_le_sum (fun i _=>weakShiftSectorSize_nonneg i) (Finset.mem_univ s)
  exact h.trans (le_add_of_nonneg_left zero_le_one)

theorem weakShift_sector (s : Fin 3) (r X lo hi t z C : Fin 4→ℝ) (L ε : ℝ)
    (hL : 0≤L) (hr : ∀v,0≤r v) (hs : (∑v,r v)=1)
    (hflow : ∀e,0≤RootMassGeometry.flow (baryField (RootMassGeometry.massVertices s) r)
      (baryField (RootMassGeometry.lowerVertices s) r) e)
    (hX : ∀i,1/16≤X i ∧ X i≤1) (ht : ∀i,0≤t i)
    (hlo : ∀i,lo i*t i≤z i) (hhi : ∀i,z i≤hi i*t i)
    (hnorm : (∑i,X i*t i)=1) (hcov : ∀e y,0≤covarianceQuad X t z C e y)
    (hmass : ∀i,|X i-baryField (RootMassGeometry.massVertices s) r i|≤L)
    (hleft : ∀i,|lo i-baryField (RootMassGeometry.lowerVertices s) r i|≤L)
    (hright : ∀i,|hi i-baryField (RootMassGeometry.upperVertices s) r i|≤L)
    (hresponse : -ε≤responsePair (cosResponse s r) X t (cosineMoment z C) 1+
      responsePair (sinResponse s r) X t (sineMoment z C) 1) :
    (1-r 2)^2/6000≤ε+112*weakShiftBound*L := by
  let q := S7Explicit.canonicalQ
  have hq := RootCriticalAliases.root_box
  have hK := weakShiftBound_sector s
  fin_cases s
  · have hv := RootMass0.weighted_vertex_lower q X lo hi t z C 1 hq hlo hhi hcov
    have hw := weighted_root_floor_gain X lo hi t z C r (RootMass0.scales q)
      (RootMass0.beta q) (RootMass0.gamma q) (RootMass0.massCoefficients q)
      (RootMass0.cosMatrix q) (RootMass0.sinMatrix q) 1 0 ε hr
      (by simpa only [add_zero] using hv) hresponse
    rw [zero_mul,zero_sub] at hw
    exact weakShift_affine X (baryField (RootMass0.massVertices q) r) lo hi
      (baryField (RootMass0.lowerVertices q) r) (baryField (RootMass0.upperVertices q) r)
      t r (RootMass0.scales q) (RootMass0.flow q r)
      (RootMass0.beta q) (RootMass0.gamma q) RootMass0.eta (RootMass0.massCoefficients q)
      RootMass0.remainderGram (RootMass0.remainderPositive q)
      weakShiftBound L ε hK hL hX ht hnorm hr hs RootMass0.eta_nonneg
      (RootMass0.remainder_nonneg q hq) hflow
      (fun i v hv=>RootMass0.remainder_margin q hq i v v le_rfl (Or.inl hv))
      hw (RootMass0.polynomial_identity r) hmass hleft hright
  · have hv := RootMass1.weighted_vertex_lower q X lo hi t z C 1 hq hlo hhi hcov
    have hw := weighted_root_floor_gain X lo hi t z C r (RootMass1.scales q)
      (RootMass1.beta q) (RootMass1.gamma q) (RootMass1.massCoefficients q)
      (RootMass1.cosMatrix q) (RootMass1.sinMatrix q) 1 0 ε hr
      (by simpa only [add_zero] using hv) hresponse
    rw [zero_mul,zero_sub] at hw
    exact weakShift_affine X (baryField (RootMass1.massVertices q) r) lo hi
      (baryField (RootMass1.lowerVertices q) r) (baryField (RootMass1.upperVertices q) r)
      t r (RootMass1.scales q) (RootMass1.flow q r)
      (RootMass1.beta q) (RootMass1.gamma q) RootMass1.eta (RootMass1.massCoefficients q)
      RootMass1.remainderGram (RootMass1.remainderPositive q)
      weakShiftBound L ε hK hL hX ht hnorm hr hs RootMass1.eta_nonneg
      (RootMass1.remainder_nonneg q hq) hflow
      (fun i v hv=>RootMass1.remainder_margin q hq i v v le_rfl (Or.inl hv))
      hw (RootMass1.polynomial_identity r) hmass hleft hright
  · have hv := RootMass2.weighted_vertex_lower q X lo hi t z C 1 hq hlo hhi hcov
    have hw := weighted_root_floor_gain X lo hi t z C r (RootMass2.scales q)
      (RootMass2.beta q) (RootMass2.gamma q) (RootMass2.massCoefficients q)
      (RootMass2.cosMatrix q) (RootMass2.sinMatrix q) 1 0 ε hr
      (by simpa only [add_zero] using hv) hresponse
    rw [zero_mul,zero_sub] at hw
    exact weakShift_affine X (baryField (RootMass2.massVertices q) r) lo hi
      (baryField (RootMass2.lowerVertices q) r) (baryField (RootMass2.upperVertices q) r)
      t r (RootMass2.scales q) (RootMass2.flow q r)
      (RootMass2.beta q) (RootMass2.gamma q) RootMass2.eta (RootMass2.massCoefficients q)
      RootMass2.remainderGram (RootMass2.remainderPositive q)
      weakShiftBound L ε hK hL hX ht hnorm hr hs RootMass2.eta_nonneg
      (RootMass2.remainder_nonneg q hq) hflow
      (fun i v hv=>RootMass2.remainder_margin q hq i v v le_rfl (Or.inl hv))
      hw (RootMass2.polynomial_identity r) hmass hleft hright
end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.weakShiftBound_lower
#print axioms KuramotoCore.QuarterKernel.weakShift_sector
