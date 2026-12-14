import ConeFlow
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Order.Interval.Set.Infinite

/-!
# An expanding quadratic cone from a positive direction in the kernel

For a symmetric nonpositive leading operator A and symmetric first correction B
compress B to ker A using its orthogonal projection P. We use the symmetric
operator R = P B P - ε I with a small positive shift outside its finite set
of forbidden eigenvalues. This operator need not be an involution. There is
no need to choose a basis of eigenvectors or to perturb a spectral subspace.
-/

namespace Dynamics

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A null direction of a negative semidefinite symmetric quadratic form
belongs to the kernel. The test vector is a multiple of d plus A d. -/
theorem nonpos_form_kernel (A : E →L[ℝ] E)
    (hAs : ∀ x y : E, ⟪A x,y⟫_ℝ = ⟪x,A y⟫_ℝ)
    (hA : ∀ x : E, ⟪x,A x⟫_ℝ ≤ 0)
    {d : E} (hz : ⟪d,A d⟫_ℝ = 0) : A d = 0 := by
  by_contra hne
  have hpos : 0 < ⟪A d,A d⟫_ℝ := real_inner_self_pos.mpr hne
  let t := (1 - ⟪A d,A (A d)⟫_ℝ) / (2 * ⟪A d,A d⟫_ℝ)
  have he : t * (2 * ⟪A d,A d⟫_ℝ) = 1 - ⟪A d,A (A d)⟫_ℝ :=
    div_mul_cancel₀ _ (mul_pos zero_lt_two hpos).ne'
  have h := hA (t • d + A d)
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, hz, ← hAs d (A d)] at h
  linarith only [he, h]

variable [FiniteDimensional ℝ E]

private theorem good_shift (C : E →L[ℝ] E) (u : E) (hu : 0 < ⟪C u,u⟫_ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε * ⟪u,u⟫_ℝ < ⟪C u,u⟫_ℝ ∧ ∀ d : E, d ≠ 0 → C d ≠ ε • d := by
  have hne : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hp : 0 < ⟪u,u⟫_ℝ := real_inner_self_pos.mpr hne
  let T : Module.End ℝ E := C.toLinearMap
  obtain ⟨ε, hε, he⟩ := (Set.Ioo_infinite (div_pos hu hp)).exists_not_mem_finite
    T.finite_hasEigenvalue
  refine ⟨ε, hε.1, (lt_div_iff₀ hp).mp hε.2, ?_⟩
  intro d hd h
  apply he
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (x := d) ⟨Module.End.mem_eigenspace_iff.mpr h, hd⟩

/-- A nonempty open cone with a strict two-level expansion test on its
closed angular section. -/
theorem exists_reflector (A B : E →L[ℝ] E)
    (hAs : ∀ x y : E, ⟪A x,y⟫_ℝ = ⟪x,A y⟫_ℝ)
    (hBs : ∀ x y : E, ⟪B x,y⟫_ℝ = ⟪x,B y⟫_ℝ)
    (hA : ∀ x : E, ⟪x,A x⟫_ℝ ≤ 0)
    (hu : ∃ u : E, A u = 0 ∧ 0 < ⟪u,B u⟫_ℝ) :
    ∃ R : E →L[ℝ] E, (∀ x y : E, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ) ∧
      (∃ u : E, 0 < coneL R u) ∧ (∀ d : E, 0 ≤ ⟪R d,A d⟫_ℝ) ∧
      (∀ d : E, d ≠ 0 → 0 ≤ coneL R d → 0 < ⟪R d,A d⟫_ℝ ∨ 0 < ⟪R d,B d⟫_ℝ) := by
  obtain ⟨u, hAu, hBu⟩ := hu
  let K : Submodule ℝ E := LinearMap.ker A.toLinearMap
  letI : CompleteSpace K := FiniteDimensional.complete ℝ K
  let P : E →L[ℝ] E := K.subtypeL ∘L K.orthogonalProjection
  have hPs (x y : E) : ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ :=
    K.inner_orthogonalProjection_left_eq_right x y
  have hP (x : E) (hx : A x = 0) : P x = x :=
    (Submodule.orthogonalProjection_eq_self_iff (K := K) (v := x)).mpr (show x ∈ K from hx)
  have hAP (x : E) : A (P x) = 0 := (K.orthogonalProjection x).property
  let C : E →L[ℝ] E := P ∘L B ∘L P
  have hC (x : E) : C x = P (B (P x)) := rfl
  have hCs (x y : E) : ⟪C x,y⟫_ℝ = ⟪x,C y⟫_ℝ := by
    rw [hC, hC, hPs, hBs, hPs]
  have hAC (x : E) : A (C x) = 0 := hAP _
  have hu' : 0 < ⟪C u,u⟫_ℝ := by
    rw [hC, hPs, hP u hAu, hBs]
    exact hBu
  obtain ⟨ε, he, he', hn⟩ := good_shift C u hu'
  let R : E →L[ℝ] E := C - ε • ContinuousLinearMap.id ℝ E
  have hR (x : E) : R x = C x - ε • x := rfl
  have hra (d : E) : ⟪R d,A d⟫_ℝ = -(ε * ⟪d,A d⟫_ℝ) := by
    rw [hR, inner_sub_left, real_inner_smul_left, ← hAs, hAC, inner_zero_left, zero_sub]
  refine ⟨R, ?_, ⟨u, ?_⟩, ?_, ?_⟩
  · intro x y
    rw [hR, hR, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hCs]
  · rw [coneL, hR, inner_sub_left, real_inner_smul_left]
    exact sub_pos.mpr he'
  · intro d
    rw [hra]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos he.le (hA d))
  · intro d hd hc
    rcases (hA d).lt_or_eq with hlt|heq
    · left
      rw [hra]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg he hlt)
    right
    have had := nonpos_form_kernel A hAs hA heq
    have hrd : A (R d) = 0 := by rw [hR, map_sub, map_smul, hAC, had, smul_zero, sub_zero]
    have hr : R d ≠ 0 := by rw [hR]; exact sub_ne_zero.mpr (hn d hd)
    have hpos := real_inner_self_pos.mpr hr
    calc
      0 < ⟪R d,R d⟫_ℝ + ε * coneL R d := add_pos_of_pos_of_nonneg hpos (mul_nonneg he.le hc)
      _ = ⟪R d,C d⟫_ℝ := by
        have hc' : C d = R d + ε • d := by rw [hR, sub_add_cancel]
        rw [hc', inner_add_right, real_inner_smul_right, coneL]
      _ = ⟪R d,B d⟫_ℝ := by rw [hC, hP d had, ← hPs, hP _ hrd]

end Dynamics

#print axioms Dynamics.nonpos_form_kernel
#print axioms Dynamics.exists_reflector
