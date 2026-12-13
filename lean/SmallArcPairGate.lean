import SmallArcNodeChart
import SmallArcPairEval
import SmallSignSound

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc SmallSign
open Current (Four)

theorem Trial.proj_swap (t : Trial) (hs : ∀i j,t.proj i j=t.proj j i) (u v : Four) :
    bil t.proj u v=bil t.proj v u := by
  unfold bil
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _=>Finset.sum_congr rfl (fun i _=>?_))
  rw [hs i j]
  ring

theorem Trial.payment_swap (t : Trial) (hs : ∀i j,t.proj i j=t.proj j i) (U W : Point) :
    t.payment U W=t.payment W U := by
  unfold payment kernel correction modes
  rw [t.proj_swap hs (t.vec U) (t.vec W)]
  ring

def pointPaid (t : Trial) (U W : Point) :=
  35/1000*U.D*W.D≤t.payment U W ∧
  35/1000*U.D*W.D+(if W.i-U.i=2 then 79/1000 else 0)≤
    t.payment U W+Arc.sign U W*t.field.raw U W

theorem pointPaid_swap (t : Trial) (hs : ∀i j,t.proj i j=t.proj j i)
    {U W : Point} (h : pointPaid t U W) : pointPaid t W U := by
  have he : ∀i j : Fin 4,i-j=2 ↔ j-i=2 := by decide
  unfold pointPaid Arc.sign ideal
  rw [t.payment_swap hs W U,t.raw_swap W U,mul_right_comm _ W.D]
  simp only [he U.i W.i]
  exact h

namespace Model

variable (a : Model) {P Q : Point}

theorem terms_nonneg (hp : P.Valid) (hq : Q.Valid) (b : Bool)
    (h : Nonnegative (a.pairTerms (tagOf P) (tagOf Q) b)) :
    0≤a.trial.eqN (a.trial.node P) (a.trial.node Q)+
      (if b then a.trial.chargeN (a.trial.node P) (a.trial.node Q) else 0) := by
  obtain ⟨hx,hx'⟩ := coord_bounds hp
  obtain ⟨hy,hy'⟩ := coord_bounds hq
  have hr := h _ _ hx hx' hy hy'
  rwa [a.pairTerms_eval _ _ b hx hx' hy hy',coord_spot a hp,coord_spot a hq] at hr

theorem pointPaid_of_pair (ht : a.trial.Sane) (hp : P.Valid) (hq : Q.Valid)
    (h : ∀b,Nonnegative (a.pairTerms (tagOf P) (tagOf Q) b)) : pointPaid a.trial P Q := by
  have hu := pow_nonneg (mul_pos hp.pos hq.pos).le 3
  have hr := mul_nonneg hu (a.terms_nonneg hp hq false (h false))
  have hs := mul_nonneg hu (a.terms_nonneg hp hq true (h true))
  simp only [Bool.false_eq_true,if_false,add_zero,if_true,mul_add,
    a.trial.node_eq hp hq,a.trial.node_charge ht hp hq] at hr hs
  exact ⟨sub_nonneg.mp hr,by linarith only [hs]⟩

theorem paid_of_pairs (ht : a.trial.Sane) (hs : ∀i j,a.trial.proj i j=a.trial.proj j i)
    (h : ∀i j : Tag, (∀b,Nonnegative (a.pairTerms i j b)) ∨
      (∀b,Nonnegative (a.pairTerms j i b))) : paid a.trial.field a.trial.payment := by
  intro P Q hp hq
  rcases h (tagOf P) (tagOf Q) with h|h
  · exact a.pointPaid_of_pair ht hp hq h
  · exact pointPaid_swap a.trial hs (a.pointPaid_of_pair ht hq hp h)

end Model
end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Model.paid_of_pairs
