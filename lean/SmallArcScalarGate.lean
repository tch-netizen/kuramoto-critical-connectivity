import SmallArcScalarZero

noncomputable section
namespace KuramotoCore.Round12.SmallArc.Scalar
open SmallSign QuarterKernel.WeakTangent

theorem at_star {j : Fin 12} {k : Fin 4} (h : siteId j k=2) :
    realMass (boxCorners j k)=mStar := by
  have he : nodes j k=star := by rw [←site_node,h]; rfl
  rw [show realMass (boxCorners j k)=corners j k from funext (boxCorners_val j k)]
  unfold corners
  rw [he,star_mass]
  funext i
  fin_cases i <;> rfl

theorem tapered {v : Model} (hv : Special v) {i : Fin 4} (hi : i≠2) :
    (taperC v i).val=1 := by
  have h : v.taper i=true := by
    rw [hv.taper]
    fin_cases i <;> first | rfl | contradiction
  simp [taperC,h]

set_option maxHeartbeats 700000 in
theorem solo_origin {v : Model} (hv : Special v) {i : Fin 4} (hi : i≠2)
    (s : Bool) {m n : Mass} (hm : realMass m=mStar) (hn : realMass n=mStar) :
    (solo v i s m n).a.val=0 := by
  have hx (k : Fin 4) : (m k).val=mStar k := congrFun hm k
  have hy (k : Fin 4) : (n k).val=mStar k := congrFun hn k
  have hz : mStar i=1 := if_neg hi
  have he : mStar 0=1 := rfl
  have hf : mStar 1=1 := rfl
  have hg : mStar 2=d := rfl
  have hh : mStar 3=1 := rfl
  change (constantPart v i s m n 0).val=0
  simp only [constantPart,main,flowTerm,Coeff.val_add,Coeff.val_sub,Coeff.val_mul,
    half_val,hx,hy,hz,he,hf,hg,hh,lCoeff_val,L,tapered hv hi,Coeff.val_num,Nat.cast_one,
    Model.aC_val,Model.gRC_val,Model.gLC_val]
  have hc := special_zero v hv i s hi
  unfold centered at hc
  linear_combination v.scale.val*hc

def SpecialCases (j : Fin 12) (A : Fin 4 → Model) :=
  ∀k,siteId j k=2 → Special (A k)

theorem trio_origin {j : Fin 12} {A : Fin 4 → Model} (hS : SpecialCases j A)
    {i a b c : Fin 4} (s : Bool) (h : active j i a b c) :
    (trio (boxCorners j) A i s a b c).a.val=0 := by
  simp only [active,decide_eq_true_eq] at h
  obtain ⟨hi,ha,hb,hc⟩ := h
  have hz {k u w : Fin 4} (h : siteId j k=2) (g : siteId j u=2) (f : siteId j w=2) :=
    solo_origin (hS k h) hi s (at_star g) (at_star f)
  have hadd (p q : Sextic Coeff) : (p+q).a.val=p.a.val+q.a.val := rfl
  simp only [trio,hadd,hz ha hb hc,hz ha hc hb,hz hb ha hc,hz hb hc ha,hz hc ha hb,
    hz hc hb ha,add_zero]

theorem cubic_of_rows {j : Fin 12} {A : Fin 4 → Model} (hS : SpecialCases j A)
    (h : ∀i s,Row j A i s) : Cubic (corners j) (fun k=>(A k).rule) := by
  intro U hu
  refine sorted_sum _ ?_
  intro a b c hab hbc
  exact test_sound U hu (h _ _ _ _ _ hab hbc) (trio_origin hS _)

end KuramotoCore.Round12.SmallArc.Scalar
end

#print axioms KuramotoCore.Round12.SmallArc.Scalar.cubic_of_rows
