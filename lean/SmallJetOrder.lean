import SmallJetFunctions

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc SmallSign

namespace Jet

theorem radius_bound {k : ℕ} {f : ℝ → ℝ}
    (h : ∃ g : ℝ → ℝ,Cont g ∧ ∀r∈unit,f r=r^k*g r) :
    ∃ C : ℝ, 0≤C ∧ ∀r : ℝ,0≤r → r≤1 → |f r|≤C*r^k := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨v,_,hv⟩ := isCompact_Icc.exists_isMaxOn ⟨0,at_zero⟩ hg.abs
  refine ⟨|g v|,abs_nonneg _,?_⟩
  intro r hr hr'
  have hm : r∈unit := ⟨hr,hr'⟩
  rw [he r hm,abs_mul,abs_of_nonneg (pow_nonneg hr k),mul_comm]
  exact mul_le_mul_of_nonneg_right (hv hm) (pow_nonneg hr k)

theorem directions (χ : Mode) (h : χ=.forward ∨ χ=.reverse) {s : ℝ}
    (hs : 0≤s) (hs' : s≤1) :
    ∃ x y : ℝ, x∈unit ∧ y∈unit ∧ (∀r,χ.X r s=r*x) ∧ ∀r,χ.Y r s=r*y := by
  have h1 : (1:ℝ)∈unit := ⟨zero_le_one,le_rfl⟩
  rcases h with rfl|rfl
  · exact ⟨1,s,h1,⟨hs,hs'⟩,fun r=>(mul_one r).symm,fun _=>rfl⟩
  · exact ⟨s,1,⟨hs,hs'⟩,h1,fun _=>rfl,fun r=>(mul_one r).symm⟩

theorem charge_two {a : Model} (ht : a.trial.Sane) {i j : Tag} {x y : ℝ}
    (hne : j.1-i.1≠2) (hx : x∈unit) (hy : y∈unit) :
    ∃g : ℝ → ℝ,Cont g ∧ ∀r,
      a.trial.chargeN (ray a i x r) (ray a j y r)=r^2*g r := by
  have hp := path a i hx
  have hq := path a j hy
  have hh : ∀i j : Fin 4, j-i≠2 → j=i ∨ (j-i=1 ∨ j-i=3) := by decide
  rcases hh i.1 j.1 hne with he|he
  · exact ⟨_,(together_first hp hq).cont,
      fun r=>same_scaled (ray_z a i x r) (ray_z a j y r) he⟩
  · exact ⟨_,(beside_first hp hq).cont,
      fun r=>turn_scaled ht (ray_z a i x r) (ray_z a j y r) he⟩

theorem radial_eval (a : Model) (i j : Tag) (b : Bool) {χ : Mode} {s x y r : ℝ}
    (hx : x∈unit) (hy : y∈unit) (hr : r∈unit) (he : χ.X r s=r*x) (hf : χ.Y r s=r*y) :
    radial χ (a.pairTerms i j b) r s=a.trial.eqN (ray a i x r) (ray a j y r)+
      (if b then a.trial.chargeN (ray a i x r) (ray a j y r) else 0) := by
  rw [radial,he,hf]
  exact a.pairTerms_eval i j b (ray_mem hx hr).1 (ray_mem hx hr).2
    (ray_mem hy hr).1 (ray_mem hy hr).2

end Jet

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Jet.radius_bound
#print axioms KuramotoCore.Round12.SmallArc.Jet.charge_two
#print axioms KuramotoCore.Round12.SmallArc.Jet.radial_eval
