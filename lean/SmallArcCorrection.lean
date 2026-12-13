import SmallArcBody
import SmallSchurGate

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc
open Current (Four)

namespace Trial

variable (t : Trial) {n : ℕ}

def zW (U : Point) (k : Fin 4) := U.D*t.vec U k
def corr (U W : Point) := U.D*W.D*t.correction U W

theorem bil_scale (U W : Point) :
    bil t.proj (t.zW U) (t.zW W)=U.D*W.D*bil t.proj (t.vec U) (t.vec W) := by
  simp only [bil,zW,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun _ _=>Finset.sum_congr rfl (fun _ _=>?_))
  ring

theorem dot_scale (U : Point) :
    dotProduct t.q (t.zW U)=U.D*dotProduct t.q (t.vec U) := by
  simp only [dotProduct,zW,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _=>by ring)

theorem corr_eq (U W : Point) :
    t.corr U W=bil t.proj (t.zW U) (t.zW W)/2+
      U.D*U.phi*dotProduct t.q (t.zW W)+W.D*W.phi*dotProduct t.q (t.zW U)-
      2*t.gamma*(U.D*U.phi)*(W.D*W.phi) := by
  rw [bil_scale,dot_scale,dot_scale,corr,correction]
  ring

theorem corr_total {P : Fin n → Point} (h : Aligned P) :
    pairInt (fun i j=>t.corr (P i) (P j))=
      bil t.proj (t.Z P) (t.Z P)/2+
      2*(∑i,sineM P i)*dotProduct t.q (t.Z P)-2*t.gamma*(∑i,sineM P i)^2 := by
  have hs : ∑i,sineM P i=integ (fun i=>(P i).D*(P i).phi) := by
    unfold sineM
    rw [group_sum,h.sine]
  rw [hs]
  simp only [pairInt,corr_eq,int_sub,int_add,int_div,int_sum,
    bil,dotProduct,int_mul,int_mul',Z,zW]
  ring

theorem correction_bound {P : Fin n → Point} (h : Aligned P)
    (hs : SchurPass t.Gmat t.proj t.q t.gamma) :
    2*(dotProduct (sineM P) (t.Z P)-bil t.Gmat (sineM P) (sineM P)+
      4/100*sumSq (sineM P))≤pairInt (fun i j=>t.corr (P i) (P j)) := by
  rw [t.corr_total h]
  linarith only [hs (sineM P) (t.Z P)]

def sqPay (U W : Point) := U.D*W.D*t.modes U W

theorem sqPay_nonneg (ht : t.Sane) (P : Fin n → Point) :
    0≤pairInt (fun i j=>t.sqPay (P i) (P j)) := by
  have he (U W : Point) : t.sqPay U W=
      t.beta*((U.D*modeP U.i)*(W.D*modeP W.i))+
      t.delta*((U.D*modeC U.i)*(W.D*modeC W.i)) := by
    unfold sqPay modes
    ring
  simp only [he,pair_add,pair_mul,pair_sep,←sq]
  exact add_nonneg (mul_nonneg ht.2.2.2.1 (sq_nonneg _))
    (mul_nonneg ht.2.2.2.2.1 (sq_nonneg _))

end Trial
end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Trial.correction_bound
#print axioms KuramotoCore.Round12.SmallArc.Trial.sqPay_nonneg
