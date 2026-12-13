import SmallArcCorrection
import SmallArcPhysical

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc
open Current (Four)

namespace Trial

variable (t : Trial) {n : ℕ} {P : Fin n → Point}

def rebate (U W : Point) :=
  U.D*t.B U/totalCap+U.D*t.E U*(W.D*W.u)/vCap

theorem payment_eq (η : Point → Rates) (U W : Point) :
    t.payment U W=t.rebate U W+t.rebate W U-
      t.residue U W-t.residue W U-
      (t.prices η).transfer U W-(t.prices η).transfer W U-
      t.corr U W-t.sqPay U W := by
  unfold payment rebate residue Prices.transfer prices corr sqPay kernel directed
  dsimp only
  ring

theorem rebate_bound (ht : t.Sane) (h : Aligned P) :
    pairInt (fun i j=>t.rebate (P i) (P j))≤
      integ (fun i=>(P i).D*t.B (P i))+integ (fun i=>(P i).D*t.E (P i)) := by
  have hb : 0 ≤ integ (fun i=>(P i).D*t.B (P i)) := int_nonneg
    (fun i=>mul_nonneg (h.valid i).D_nonneg (ht.2.2.2.2.2 _ (h.valid i)).2.1)
  have he : 0 ≤ integ (fun i=>(P i).D*t.E (P i)) := int_nonneg
    (fun i=>mul_nonneg (h.valid i).D_nonneg (ht.2.2.2.2.2 _ (h.valid i)).2.2)
  simp only [rebate,pair_add,pair_div,pair_sep]
  apply add_le_add
  · apply (div_le_iff₀ (by unfold totalCap; norm_num : 0<totalCap)).mpr
    simp only [pairInt,int_const h.size,int_mul]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left N_bounds.2 hb)
  · apply (div_le_iff₀ (by unfold vCap; norm_num : 0<vCap)).mpr
    exact mul_le_mul_of_nonneg_left h.upper he

theorem payment_bound (ht : t.Sane) (h : Aligned P) (η : Point → Rates) :
    pairInt (fun i j=>t.payment (P i) (P j))≤
      2*(integ (fun i=>(P i).D*t.B (P i))+integ (fun i=>(P i).D*t.E (P i)))-
      2*pairInt (fun i j=>t.residue (P i) (P j))-
      2*pairInt (fun i j=>(t.prices η).transfer (P i) (P j))-
      pairInt (fun i j=>t.corr (P i) (P j)) := by
  simp only [t.payment_eq η,pair_add,pair_sub]
  rw [pair_rev (fun i j=>t.rebate (P i) (P j)),
    pair_rev (fun i j=>t.residue (P i) (P j)),
    pair_rev (fun i j=>(t.prices η).transfer (P i) (P j))]
  linarith only [t.rebate_bound ht h,t.sqPay_nonneg ht P]

def Good : Prop :=
  t.Sane ∧ SchurPass t.Gmat t.proj t.q t.gamma ∧ paid t.field t.payment

def debit (η : Point → Rates) (m : Four) (U : Point) :=
  t.cost m U+(t.prices η).fee m U

theorem debit_bound (ht : t.Good) {θ : Phase n} (G : Graph n) (hl : IsLocalMinimum G θ)
    (hd : S7Explicit.mu0*(n:ℝ)≤(minimumDegree G:ℝ)+1) (h : Aligned P) (hp : Tracks θ P)
    {η : Point → Rates} (hq : (t.prices η).Valid (boxesOf P)) :
    11/1000*V P^2 ≤ integ (fun i=>(P i).D*t.debit η (boxesOf P) (P i)) := by
  have he := physical_le G hl hd h hp (t.valid_field ht.1) ht.2.2 hq
  rw [t.ideal_total ht.1 h] at he
  simp only [debit,cost,mul_add,int_add]
  linarith only [he,t.payment_bound ht.1 h η,t.correction_bound h ht.2.1]

end Trial
end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Trial.debit_bound
