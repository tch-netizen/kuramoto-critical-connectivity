import SmallArcCubicCheck
import SmallModelPack
import WeakTangentZeros

noncomputable section
namespace KuramotoCore.Round12.SmallArc.Scalar
open SmallSign QuarterKernel.WeakTangent
open Current (Four)

structure Special (v : Model) : Prop where
  axes : criticalAxes.fits v.trial
  taper : v.taper=![true,true,false,true]
  r0 : ∀s,v.right 0 s 0=starFlat
  l0 : ∀s,v.left 0 s 0=starFlat
  l1 : ∀s,v.left 1 s 0=starSteep
  r3 : ∀s,v.right 3 s 0=starSteep

def factor := 2/(A+1)

theorem factor_ax : 2*A/(A+1)=factor*A := by unfold factor; ring

theorem factor_sum : factor*(A+1)=2 := by
  exact div_mul_cancel₀ _ (by have := A_pos; positivity)

theorem scaled_starG : starG.val=factor*G := by
  change 2*A/(A+1)*KC+2/(A+1)*(K0-K1)=_
  rw [factor_ax]
  unfold G g0 g1 factor
  ring

theorem scaled_flat : starFlat.val=factor*(G/w) := by
  rw [starFlat,Coeff.val_mul,scaled_starG,iwCoeff_val]
  ring

theorem scaled_steep : starSteep.val=factor*(G*w) := by
  rw [starSteep,Coeff.val_mul,scaled_starG,wCoeff_val]
  ring

def centered (v : Model) (i : Fin 4) (s : Bool) :=
  v.trial.a i-2*d*(v.trial.gR i+v.trial.gL i)+
    (mStar (i+1)-d)*(v.right i s 0).val+(mStar (i+3)-d)*(v.left i s 0).val

theorem special_center (v : Model) (hv : Special v) (s : Bool) :
    centered v 0 s=0 := by
  unfold centered
  rw [hv.r0,hv.l0,scaled_flat]
  have h := hv.axes
  simp only [Trial.a,Trial.gR,Trial.gL,Trial.dot,Trial.k,step,basis,
    Prod.fst_sub,Prod.snd_sub,h.1,h.2.1,h.2.2.1,h.2.2.2]
  change 2+(2*A/(A+1)*0*0+factor*K0*K0)-
    2*d*(2*A/(A+1)*(0-1)*0+factor*(1-0)*K0+
      (2*A/(A+1)*(1-0)*0+factor*(0- -1)*K0))+
      (1-d)*(factor*(G/w))+(1-d)*(factor*(G/w))=0
  rw [factor_ax]
  have hc := central_zero
  change (A+1)+(A*0^2+K0^2)-4*K0+(2*K0+G/w)*(2*(1-d))=0 at hc
  linear_combination factor*hc-factor_sum

theorem special_face :
    2+(factor*A*KC*KC+factor*K1*K1)-
    2*d*((factor*A*KC+factor*K1)+(factor*A*KC-factor*K1))+
    (1-d)*(factor*(G*w))=0 := by
  have hc := face_zero
  change A+1+(A*(-KC)^2+(-K1)^2)-2*(A*KC-K1+(A*KC+K1)*d)+
    (2*(A*KC-K1)+G*w)*(1-d)=0 at hc
  linear_combination factor*hc-factor_sum

theorem special_left (v : Model) (hv : Special v) (s : Bool) :
    centered v 1 s=0 := by
  unfold centered
  rw [hv.l1,scaled_steep]
  have h := hv.axes
  simp only [Trial.a,Trial.gR,Trial.gL,Trial.dot,Trial.k,step,basis,
    Prod.fst_sub,Prod.snd_sub,h.1,h.2.1,h.2.2.1,h.2.2.2]
  change 2+(2*A/(A+1)*(-KC)*(-KC)+factor*(-K1)*(-K1))-
    2*d*(2*A/(A+1)*(-1-0)*(-KC)+factor*(0-1)*(-K1)+
      (2*A/(A+1)*(0-1)*(-KC)+factor*(1-0)*(-K1)))+
      (d-d)*(v.right 1 s 0).val+(1-d)*(factor*(G*w))=0
  rw [factor_ax]
  linear_combination special_face

theorem special_right (v : Model) (hv : Special v) (s : Bool) :
    centered v 3 s=0 := by
  unfold centered
  rw [hv.r3,scaled_steep]
  have h := hv.axes
  simp only [Trial.a,Trial.gR,Trial.gL,Trial.dot,Trial.k,step,basis,
    Prod.fst_sub,Prod.snd_sub,h.1,h.2.1,h.2.2.1,h.2.2.2]
  change 2+(2*A/(A+1)*KC*KC+factor*(-K1)*(-K1))-
    2*d*(2*A/(A+1)*(1-0)*KC+factor*(0- -1)*(-K1)+
      (2*A/(A+1)*(0- -1)*KC+factor*(-1-0)*(-K1)))+
      (1-d)*(factor*(G*w))+(d-d)*(v.left 3 s 0).val=0
  rw [factor_ax]
  linear_combination special_face

theorem special_zero (v : Model) (hv : Special v) (i : Fin 4) (s : Bool) (hi : i≠2) :
    centered v i s=0 := by
  fin_cases i
  · exact special_center v hv s
  · exact special_left v hv s
  · contradiction
  · exact special_right v hv s

end KuramotoCore.Round12.SmallArc.Scalar
end

#print axioms KuramotoCore.Round12.SmallArc.Scalar.special_zero
