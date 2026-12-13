import SmallJetOrder
import SmallJetFourth
import SmallJetStar

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc SmallSign

namespace Jet

variable {a : Model} {i j : Tag} {χ : Mode}

theorem lower_order (hb : a.Roots) (i j : Tag) (hu : χ=.forward ∨ χ=.reverse) :
    Vanishes χ (a.pairTerms i j false) 4 := by
  intro s hs hs'
  obtain ⟨x,y,hx,hy,he,hf⟩ := directions χ hu hs hs'
  obtain ⟨g,hg,eq⟩ := eq_four hb i j hx hy
  apply radius_bound
  refine ⟨g,hg,?_⟩
  intro r hr
  rw [radial_eval a i j false hx hy hr (he r) (hf r),if_neg (by decide : ¬false=true),add_zero]
  exact eq r hr

theorem upper_order (hb : a.Roots) (ht : a.trial.Sane) (hn : j.1-i.1≠2)
    (hu : χ=.forward ∨ χ=.reverse) : Vanishes χ (a.pairTerms i j true) 2 := by
  intro s hs hs'
  obtain ⟨x,y,hx,hy,he,hf⟩ := directions χ hu hs hs'
  obtain ⟨g,hg,eq⟩ := eq_four hb i j hx hy
  obtain ⟨p,hp,ep⟩ := charge_two ht hn hx hy
  apply radius_bound
  refine ⟨fun r=>r^2*g r+p r,((First.arg.cont.pow 2).mul hg).add hp,?_⟩
  intro r hr
  rw [radial_eval a i j true hx hy hr (he r) (hf r),if_pos rfl,ep]
  change a.trial.eqN (a.spot i (r*x)) (a.spot j (r*y))+_=_
  rw [eq r hr]
  ring

theorem beside_zero (a : Model) (i j : Tag) (s : ℝ) :
    beside a i j 1 s 0=starLead a i j s := by
  simp only [beside,price,turn,common,ray_iu3,ray_U,ray_T,starLead,
    zero_mul,mul_zero,one_mul,mul_one,sub_zero,add_zero]
  rfl

theorem critical_order (hb : a.Roots) (ht : a.trial.Sane) (hz : a.Tangent)
    (h : a.taper 0=true) (hi : i.1=0) (hj : j.1=1 ∨ j.1=3) (hn : i.2≠j.2) :
    Critical (a.pairTerms i j true) ((2*width)^2*starSteep) iwCoeff := by
  intro s hs hs'
  have hx : (1:ℝ)∈unit := ⟨zero_le_one,le_rfl⟩
  have hy : s∈unit := ⟨hs,hs'⟩
  obtain ⟨g,hg,eq⟩ := eq_four hb i j hx hy
  obtain ⟨v,hv,ev⟩ := (beside_first (path a i hx) (path a j hy)).slope
  have he := (beside_zero a i j s).trans (starLead_eq hz h hi hj hn s)
  have hd : j.1-i.1=1 ∨ j.1-i.1=3 := by rw [hi,sub_zero]; exact hj
  apply radius_bound
  refine ⟨fun r=>r*g r+v r,(First.arg.cont.mul hg).add hv,?_⟩
  intro r hr
  have ec : a.trial.chargeN (ray a i 1 r) (ray a j s r)=r^2*beside a i j 1 s r :=
    turn_scaled ht (ray_z a i 1 r) (ray_z a j s r) hd
  rw [radial_eval a i j true hx hy hr (show Mode.forward.X r s=r*1 from (mul_one r).symm)
    rfl,if_pos rfl,ec,ev r,he]
  change a.trial.eqN (a.spot i (r*1)) (a.spot j (r*s))+_-_=_
  rw [eq r hr]
  ring

end Jet

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Jet.lower_order
#print axioms KuramotoCore.Round12.SmallArc.Jet.upper_order
#print axioms KuramotoCore.Round12.SmallArc.Jet.beside_zero
#print axioms KuramotoCore.Round12.SmallArc.Jet.critical_order
