import MeanZero
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# An analytic potential on the mean-zero Euclidean space
-/
noncomputable section

open Set InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace Dynamics.Quarter
variable {n : ℕ}

def potential (G : Graph n) (x : H n) := energy G (L n x)

theorem potential_contDiff (G : Graph n) : ContDiff ℝ ω (potential G) := by
  refine ContDiff.sum (s := edges G)
    (f := fun p x => 1 - Real.cos (d (L n x) p)) ?_
  intro p _
  let P : Fin n → Phase n →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  let l : H n →L[ℝ] ℝ := (P p.1 - P p.2).comp (L n).toContinuousLinearMap
  have hl : ContDiff ℝ ω (fun x => d (L n x) p) := l.contDiff
  exact contDiff_const.sub (Real.contDiff_cos.comp hl)

theorem potential_analytic (G : Graph n) :
    AnalyticOnNhd ℝ (potential G) Set.univ :=
  (potential_contDiff G).analyticOnNhd

theorem potential_gradient (G : Graph n) (x : H n) :
    HasGradientAt (potential G) (-(torqueField G 0 x)) x := by
  have hd := ((potential_contDiff G).differentiable (by simp) x).hasFDerivAt
  have he : fderiv ℝ (potential G) x = toDual ℝ (H n) (-(torqueField G 0 x)) := by
    ext v
    have hx := line_at_zero x v
    have hd' : HasFDerivAt (potential G) (fderiv ℝ (potential G) x)
        ((fun t : ℝ => x + t • v) 0) := by simpa using hd
    have h := hd'.comp_hasDerivAt 0 hx
    change HasDerivAt (fun t : ℝ => potential G (x + t • v))
        (fderiv ℝ (potential G) x v) 0 at h
    simp_rw [potential, map_add, map_smul] at h
    rw [toDual_apply,inner_neg_left,real_inner_comm v, inner_torqueField,zero_add,neg_neg]
    exact h.unique (energy_deriv G (L n x) (L n v))
  rw [hasGradientAt_iff_hasFDerivAt, ← he]
  exact hd

#print axioms potential_analytic
#print axioms potential_gradient
end Dynamics.Quarter

namespace Dynamics
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {V : E → ℝ} {F : E → E}

theorem field_contDiff (hV : ContDiff ℝ ω V)
    (hg : ∀ x, HasGradientAt V (-(F x)) x) :
    ContDiff ℝ 2 F := by
  have he : F = fun x => -gradient V x := by
    funext x
    rw [(hg x).gradient,neg_neg]
  rw [he]
  have ht : ContDiff ℝ 2 (fderiv ℝ V) := hV.fderiv_right (by simp)
  let T : NormedSpace.Dual ℝ E →L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact (T.contDiff.comp ht).neg

theorem field_symm (hV : ContDiff ℝ ω V)
    (hg : ∀ x, HasGradientAt V (-(F x)) x) (z x y : E) :
    ⟪fderiv ℝ F z x,y⟫_ℝ = ⟪x,fderiv ℝ F z y⟫_ℝ := by
  have hs := hV.contDiffAt.isSymmSndFDerivAt_of_omega (x := z)
  let T : E →L[ℝ] NormedSpace.Dual ℝ E := (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hd := ((field_contDiff hV hg).differentiable (by norm_num) z).hasFDerivAt
  have he : fderiv ℝ V = fun u => T (-(F u)) := funext fun u => (hg u).hasFDerivAt.fderiv
  have hh : HasFDerivAt (fderiv ℝ V) (T.comp (-(fderiv ℝ F z))) z := by
    rw [he]
    exact T.hasFDerivAt.comp z hd.neg
  have he' := hs x y
  rw [hh.fderiv] at he'
  change ⟪-(fderiv ℝ F z x),y⟫_ℝ = ⟪-(fderiv ℝ F z y),x⟫_ℝ at he'
  rw [inner_neg_left,inner_neg_left,neg_inj,real_inner_comm x (fderiv ℝ F z y)] at he'
  exact he'

omit [CompleteSpace E] in
theorem field_symmH {J : E → E →L[ℝ] E}
    (hd : Differentiable ℝ J) (hs : ∀ z x y, ⟪J z x,y⟫_ℝ = ⟪x,J z y⟫_ℝ)
    (z e x y : E) :
    ⟪fderiv ℝ J z e x,y⟫_ℝ = ⟪x,fderiv ℝ J z e y⟫_ℝ := by
  let t (x y : E) : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ E y)
  have h (x y : E) : HasFDerivAt (fun u => ⟪x,J u y⟫_ℝ) ((t x y).comp (fderiv ℝ J z)) z :=
    (t x y).hasFDerivAt.comp z (hd z).hasFDerivAt
  have he : (fun u => ⟪y,J u x⟫_ℝ) = (fun u => ⟪x,J u y⟫_ℝ) := by
    funext u
    rw [← hs u y x, real_inner_comm x (J u y)]
  have h' := h y x
  rw [he] at h'
  rw [real_inner_comm y (fderiv ℝ J z e x)]
  exact DFunLike.congr_fun (h'.unique (h x y)) e

#print axioms field_contDiff
#print axioms field_symm
#print axioms field_symmH
end Dynamics
