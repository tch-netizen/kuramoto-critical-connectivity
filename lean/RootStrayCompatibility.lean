import RootStray0
import RootStray1
import RootStray2
import RootMassGeometry
import OrderedMomentDihedral

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootStrayCompatibility
open OrderedMass

noncomputable def cosWeight (s : Fin 3) (r : Fin 4→ℝ) : ℝ :=
  ![RootStray0.cosWeight S7Explicit.canonicalQ r,
    RootStray1.cosWeight S7Explicit.canonicalQ r,
    RootStray2.cosWeight S7Explicit.canonicalQ r] s
noncomputable def sinWeight (s : Fin 3) (r : Fin 4→ℝ) : ℝ :=
  ![RootStray0.sinWeight S7Explicit.canonicalQ r,
    RootStray1.sinWeight S7Explicit.canonicalQ r,
    RootStray2.sinWeight S7Explicit.canonicalQ r] s
noncomputable def mass (s : Fin 3) (r : Fin 4→ℝ) : Fin 4→ℝ :=
  baryField (RootMassGeometry.massVertices s) r

theorem weight_bounds (s : Fin 3) (r : Fin 4→ℝ)
    (hr : ∀i,0≤r i) (hs : (∑i,r i)=1) :
    ((1/4:ℝ)≤cosWeight s r ∧ cosWeight s r≤1) ∧
    ((1/4:ℝ)≤sinWeight s r ∧ sinWeight s r≤1) := by
  fin_cases s
  · exact ⟨RootStray0.cos_weight_bounds _ RootCriticalAliases.root_box r hr hs,
      RootStray0.sin_weight_bounds _ RootCriticalAliases.root_box r hr hs⟩
  · exact ⟨RootStray1.cos_weight_bounds _ RootCriticalAliases.root_box r hr hs,
      RootStray1.sin_weight_bounds _ RootCriticalAliases.root_box r hr hs⟩
  · exact ⟨RootStray2.cos_weight_bounds _ RootCriticalAliases.root_box r hr hs,
      RootStray2.sin_weight_bounds _ RootCriticalAliases.root_box r hr hs⟩

theorem sector_compatibility (s : Fin 3) (r : Fin 4→ℝ)
    (hr : ∀i,0≤r i) (hs : (∑i,r i)=1)
    (hf : 0≤mass s r 2*mass s r 3-mass s r 0*(S7Explicit.mu0-mass s r 0)/2) :
    (1/100000:ℝ)≤4*sinWeight s r*mass s r 1*(S7Explicit.mu0-mass s r 0-mass s r 1)-
      (cosWeight s r+sinWeight s r)*(mass s r 0)^2 ∧
    (1/100000:ℝ)≤4*cosWeight s r*mass s r 0*(S7Explicit.mu0-mass s r 0-mass s r 1)-
      (cosWeight s r+sinWeight s r)*(mass s r 1)^2 := by
  fin_cases s
  · have h := RootStray0.compatibility S7Explicit.canonicalQ RootCriticalAliases.root_box r hr hs
    rw [RootCriticalAliases.e34_alias] at h
    exact h hf
  · have h := RootStray1.compatibility S7Explicit.canonicalQ RootCriticalAliases.root_box r hr hs
    rw [RootCriticalAliases.e34_alias] at h
    exact h hf
  · have h := RootStray2.compatibility S7Explicit.canonicalQ RootCriticalAliases.root_box r hr hs
    rw [RootCriticalAliases.e34_alias] at h
    exact h hf

/-- A single pair of response weights works on the entire ordered common-flow domain. -/
theorem ordered_compatibility (X : Fin 4→ℝ)
    (hs : (∑i,X i)=1) (hmax : ∀i,X i≤X 0) (h13 : X 3≤X 1)
    (hn1 : ∀i,S7Explicit.mu0≤X i+2*X (i+1))
    (hn3 : ∀i,S7Explicit.mu0≤X i+2*X (i+3))
    (hf : X 0*(S7Explicit.mu0-X 0)/2≤X 2*X 3) :
    ∃ (s : Fin 3) (r : Fin 4→ℝ), (∀i,0≤r i) ∧ (∑i,r i)=1 ∧ mass s r=X ∧
      ((1/4:ℝ)≤cosWeight s r ∧ cosWeight s r≤1) ∧
      ((1/4:ℝ)≤sinWeight s r ∧ sinWeight s r≤1) ∧
      (1/100000:ℝ)≤4*sinWeight s r*X 1*(S7Explicit.mu0-X 0-X 1)-
        (cosWeight s r+sinWeight s r)*(X 0)^2 ∧
      (1/100000:ℝ)≤4*cosWeight s r*X 0*(S7Explicit.mu0-X 0-X 1)-
        (cosWeight s r+sinWeight s r)*(X 1)^2 := by
  have hmu : S7Explicit.mu0<3/4 := lt_trans S7Explicit.mu0_bounds.2 (by norm_num)
  obtain ⟨s,r,hr,hrs,hrep⟩ := ordered_mass_interpolation S7Explicit.mu0 X hmu hs hmax h13 hn1 hn3
  have hX : mass s r=X := by
    funext i
    rw [mass,RootMassGeometry.bary_mass_eq,← hrep i]
  have hp := sector_compatibility s r hr hrs (by rw [hX]; exact sub_nonneg.mpr hf)
  rw [hX] at hp
  obtain ⟨ha,hb⟩ := weight_bounds s r hr hrs
  exact ⟨s,r,hr,hrs,hX,ha,hb,hp.1,hp.2⟩

/-- Dihedral relabeling covers all positive four-mass stationary common-flow parents. -/
theorem global_compatibility (X : Fin 4→ℝ) (F : ℝ)
    (hX : ∀i,0<X i) (hs : (∑i,X i)=1)
    (hF : ∀i,X i*(S7Explicit.mu0-X i)/2≤F ∧ F≤X i*X (i+1)) :
    ∃ (k : Fin 4) (b : Bool) (s : Fin 3) (r : Fin 4→ℝ),
      (∀i,0≤r i) ∧ (∑i,r i)=1 ∧ mass s r=(fun i => X (dihedralIndex k b i)) ∧
      (∀i,X (dihedralIndex k b i)≤X (dihedralIndex k b 0)) ∧
      X (dihedralIndex k b 3)≤X (dihedralIndex k b 1) ∧
      ((1/4:ℝ)≤cosWeight s r ∧ cosWeight s r≤1) ∧
      ((1/4:ℝ)≤sinWeight s r ∧ sinWeight s r≤1) ∧
      (1/100000:ℝ)≤4*sinWeight s r*mass s r 1*(S7Explicit.mu0-mass s r 0-mass s r 1)-
        (cosWeight s r+sinWeight s r)*(mass s r 0)^2 ∧
      (1/100000:ℝ)≤4*cosWeight s r*mass s r 0*(S7Explicit.mu0-mass s r 0-mass s r 1)-
        (cosWeight s r+sinWeight s r)*(mass s r 1)^2 := by
  obtain ⟨k,b,hmax,h13⟩ := exists_ordered_dihedral X
  have hn1 : ∀i,S7Explicit.mu0≤X i+2*X (i+1) := by
    intro i
    have hh := (hF i).1.trans (hF i).2
    nlinarith only [hh,hX i]
  have hn3 : ∀i,S7Explicit.mu0≤X i+2*X (i+3) := by
    intro i
    have hi : (i+3)+1=i := by fin_cases i <;> decide
    have hh := (hF i).1.trans (hF (i+3)).2
    rw [hi] at hh
    nlinarith only [hh,hX i]
  obtain ⟨hd1,hd3⟩ := dihedral_neighbor_bounds S7Explicit.mu0 X hn1 hn3 k b
  have hfd := common_flow_dihedral S7Explicit.mu0 F X hF k b
  have he : (2:Fin 4)+1=3 := rfl
  have hf : X (dihedralIndex k b 0)*(S7Explicit.mu0-X (dihedralIndex k b 0))/2≤
      X (dihedralIndex k b 2)*X (dihedralIndex k b 3) := by
    simpa only [he] using (hfd 0).1.trans (hfd 2).2
  obtain ⟨s,r,hr,hrs,hrep,ha,hb,_hp0,_hp1⟩ := ordered_compatibility
    (fun i => X (dihedralIndex k b i)) (by rw [dihedral_sum,hs]) hmax h13 hd1 hd3 hf
  have hp := sector_compatibility s r hr hrs (by rw [hrep]; exact sub_nonneg.mpr hf)
  exact ⟨k,b,s,r,hr,hrs,hrep,hmax,h13,ha,hb,hp.1,hp.2⟩

end KuramotoCore.QuarterKernel.RootStrayCompatibility
#print axioms KuramotoCore.QuarterKernel.RootStrayCompatibility.sector_compatibility
#print axioms KuramotoCore.QuarterKernel.RootStrayCompatibility.ordered_compatibility
#print axioms KuramotoCore.QuarterKernel.RootStrayCompatibility.global_compatibility

