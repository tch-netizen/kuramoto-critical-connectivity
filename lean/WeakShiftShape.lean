import WeakShiftSector

open scoped BigOperators
namespace KuramotoCore.QuarterKernel
open RootResponseControl

theorem weakShift_vertex_bounds (s : Fin 3) (v i : Fin 4) :
    0≤RootMassGeometry.massVertices s v i ∧ RootMassGeometry.massVertices s v i≤1 := by
  have h : 0≤OrderedMass.deficitVertex s v i ∧ OrderedMass.deficitVertex s v i≤1 := by
    fin_cases s <;> fin_cases v <;> fin_cases i <;> norm_num [OrderedMass.deficitVertex]
  rw [RootMassGeometry.mass_vertices_eq]
  unfold OrderedMass.massVertex
  have hu : 0≤3-4*S7Explicit.mu0 := by linarith only [S7Explicit.mu0_bounds.2]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h.2 hu,S7Explicit.mu0_bounds.1]
  · linarith only [mul_nonneg hu h.1,S7Explicit.mu0_bounds.1]

theorem weakShift_vertex_distance (s : Fin 3) (r : Fin 4→ℝ)
    (hr : ∀v,0≤r v) (hs : (∑v,r v)=1) (i : Fin 4) :
    |baryField (RootMassGeometry.massVertices s) r i-RootMassGeometry.massVertices s 2 i|≤1-r 2 := by
  let m := fun v=>RootMassGeometry.massVertices s v i
  have h (v : Fin 4) : |r v*(m v-m 2)|≤r v := by
    have h1 := weakShift_vertex_bounds s v i
    have h2 := weakShift_vertex_bounds s 2 i
    have hd : |m v-m 2|≤1 := by
      dsimp [m]
      rw [abs_le]
      constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]
    rw [abs_mul,abs_of_nonneg (hr v)]
    exact (mul_le_mul_of_nonneg_left hd (hr v)).trans (mul_one _).le
  change |(∑v,r v*m v)-m 2|≤_
  have he : (∑v,r v*m v)-m 2=∑v,r v*(m v-m 2) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul]
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [weakShift_sum_four] at hs ⊢
  simp only [sub_self,mul_zero,abs_zero]
  linarith only [h 0,h 1,h 3,hs]

/-- A joint response at the actual masses suffices. Its coefficient matrices
may be chosen using the shifted masses, which enjoy exact common flow. -/
theorem weakShift_shape (s : Fin 3) (r X t z C : Fin 4→ℝ) (Δ ε : ℝ)
    (hΔ : 0≤Δ) (hr : ∀v,0≤r v) (hs : (∑v,r v)=1)
    (hrep : baryField (RootMassGeometry.massVertices s) r=weakShift X Δ)
    (hflow : ∀e,0≤RootMassGeometry.flow (weakShift X Δ)
      (fun i=>(S7Explicit.mu0-weakShift X Δ i)/2) e)
    (hX : ∀i,1/16≤X i ∧ X i≤1) (ht : ∀i,0≤t i)
    (hlo : ∀i,((S7Explicit.mu0-Δ-X i)/2)*t i≤z i)
    (hhi : ∀i,z i≤X (RootMassGeometry.smallNeighbor i)*t i)
    (hnorm : (∑i,X i*t i)=1) (hcov : ∀e y,0≤covarianceQuad X t z C e y)
    (hresponse : -ε≤responsePair (cosResponse s r) X t (cosineMoment z C) 1+
      responsePair (sinResponse s r) X t (sineMoment z C) 1) :
    ∀i,|X i-RootMassGeometry.massVertices s 2 i|≤
      200*Δ+Real.sqrt (6000*(ε+112*weakShiftBound*(200*Δ))) := by
  have hh (i : Fin 4) : |X i-weakShift X Δ i|≤200*Δ := by
    rw [abs_sub_comm]
    exact weakShift_close X Δ hΔ (fun j=>⟨le_trans (by norm_num) (hX j).1,(hX j).2⟩) i
  have hl : baryField (RootMassGeometry.lowerVertices s) r=
      fun i=>(S7Explicit.mu0-weakShift X Δ i)/2 := by
    funext i
    rw [RootMassGeometry.bary_lower_eq s r hs,hrep]
  have hu : baryField (RootMassGeometry.upperVertices s) r=
      fun i=>weakShift X Δ (RootMassGeometry.smallNeighbor i) := by
    funext i
    rw [RootMassGeometry.bary_upper_eq,hrep]
  have hp : (1-r 2)^2/6000≤ε+112*weakShiftBound*(200*Δ) := by
    apply weakShift_sector s r X (fun i=>(S7Explicit.mu0-Δ-X i)/2)
      (fun i=>X (RootMassGeometry.smallNeighbor i)) t z C (200*Δ) ε
      (by positivity) hr hs _ hX ht hlo hhi hnorm hcov _ _ _ hresponse
    · rwa [hrep,hl]
    · rwa [hrep]
    · rw [hl]
      intro i
      have hi := abs_le.mp (hh i)
      rw [abs_le]
      constructor <;> linarith only [hi.1,hi.2,hΔ]
    · rw [hu]
      exact fun i=>hh _
  have hd : 1-r 2≤Real.sqrt (6000*(ε+112*weakShiftBound*(200*Δ))) := by
    have h2 : (1-r 2)^2≤6000*(ε+112*weakShiftBound*(200*Δ)) := by linarith only [hp]
    exact Real.le_sqrt_of_sq_le h2
  intro i
  have hx := weakShift_vertex_distance s r hr hs i
  rw [hrep] at hx
  exact (abs_sub_le _ (weakShift X Δ i) _).trans (add_le_add (hh i) (hx.trans hd))

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.weakShift_shape
