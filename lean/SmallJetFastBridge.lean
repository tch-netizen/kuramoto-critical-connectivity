import SmallJetTrim
import SmallArcPairGate
import SmallSignFastAtlas
import SmallSignFastSound

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc SmallSign

namespace Jet

namespace Accelerated

variable {a : Model} {b : Bounds} {i j : Tag}

theorem lower_valid (ha : a.Ready b) (h : Fast.Lower (a.pairTerms i j false)) :
    Nonnegative (a.pairTerms i j false) := by
  obtain ⟨_,_,hf,hr⟩ := h
  exact Fast.regular hf hr (lower_order ha.roots i j (Or.inl rfl))
    (lower_order ha.roots i j (Or.inr rfl))

theorem upper_valid (ha : a.Ready b) (h : Fast.Upper a i j (a.pairTerms i j true)) :
    Nonnegative (a.pairTerms i j true) := by
  rcases h with ⟨_,hp⟩|⟨hn,_,_,hf,hr⟩|⟨hn,hi,hj,hd,ht,_,_,hf,hr⟩
  · exact Fast.plain hp
  · exact Fast.regular hf hr (upper_order ha.roots ha.sane hn (Or.inl rfl))
      (upper_order ha.roots ha.sane hn (Or.inr rfl))
  · exact Fast.special hf hr (critical_order ha.roots ha.sane ha.tangent ht hi hj hd)
      (upper_order ha.roots ha.sane hn (Or.inr rfl))

theorem entry_valid (ha : a.Ready b) (h : Fast.Entry a i j) :
    ∀u,Nonnegative (a.pairTerms i j u) := by
  rintro (_|_)
  · exact lower_valid ha h.1
  · exact upper_valid ha h.2

theorem atlas_paid (ha : a.Ready b) (h : Fast.Atlas a) : paid a.trial.field a.trial.payment :=
  a.paid_of_pairs ha.sane ha.squares.2 (fun i j=>
    (h i j).imp (entry_valid ha) (entry_valid ha))

theorem exclusion {k : Fin 12} {t : Fin 4 → Model} (hp : Prepared k b t)
    (hc : Cubic (corners k) (fun v=>(t v).rule)) (h : ∀v,Fast.Atlas (t v)) :
    Excludes (corners k) :=
  hp.excludes hc (fun v=>atlas_paid (hp.2 v) (h v))

end Accelerated

end Jet

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Jet.Accelerated.lower_valid
#print axioms KuramotoCore.Round12.SmallArc.Jet.Accelerated.upper_valid
#print axioms KuramotoCore.Round12.SmallArc.Jet.Accelerated.entry_valid
#print axioms KuramotoCore.Round12.SmallArc.Jet.Accelerated.atlas_paid
#print axioms KuramotoCore.Round12.SmallArc.Jet.Accelerated.exclusion
