import SmallArcLift
import SmallModelCorners

noncomputable section
namespace KuramotoCore.Round12.SmallArc.Scalar
open Arc SmallSign Model
open Current (Four)

abbrev Mass := Fin 4 → Coeff

def taperC (a : Model) (i : Fin 4) : Coeff := if a.taper i then 1 else 0
def pm (s : Bool) : Coeff := if s then -1 else 1

def half (x : Coeff) := x*Coeff.rat 1 2

def main (a : Model) (i : Fin 4) (s : Bool) (n : Mass) :=
  n i*a.aC i-(lCoeff-n i)*(a.gRC i+a.gLC i)+
    a.add1 i s*(n 2-half (lCoeff-n 1))+a.add3 i s*(n 2-half (lCoeff-n 3))

def flowTerm (m n : Mass) (j : Fin 4) :=
  m 2*n 3-half (m j*(lCoeff-n j))

def constantPart (a : Model) (i : Fin 4) (s : Bool) (m n : Mass) : Controls :=
  fun k=>a.scale*(main a i s n+
    (n (i+1)-half (lCoeff-n i))*a.right i s k+
    (n (i+3)-half (lCoeff-n i))*a.left i s k+
    (1-taperC a i)*a.E i s k+
    flowTerm m n 0*elevated (a.eta0 i s) k+
    flowTerm m n 1*elevated (a.eta1 i s) k)

def linearPart (a : Model) (i : Fin 4) (s : Bool) (n : Mass) : Controls :=
  fun k=>a.scale*(half (n i*pm s)*(a.left i s k-a.right i s k)+
    a.B i s k+taperC a i*a.E i s k)

def solo (a : Model) (i : Fin 4) (s : Bool) (m n : Mass) :=
  lift (constantPart a i s m n) (linearPart a i s n) (a.scale*(n i*a.weightC (i+1)))

def realMass (m : Mass) : Four := fun i=>(m i).val

theorem half_val (v : Coeff) : (half v).val=v.val/2 := by
  norm_num [half]
  ring

theorem pm_mul (U : Point) : (pm (Model.sign U)).val*|U.z|=U.z := by
  by_cases hz : U.z<0
  · norm_num [pm,Model.sign,hz,abs_of_neg hz]
  · norm_num [pm,Model.sign,hz,abs_of_nonneg (le_of_not_gt hz)]

theorem taper_mul (a : Model) (i : Fin 4) (x : ℝ) :
    (1-(taperC a i).val)+x*(taperC a i).val=(if a.taper i then x else 1) := by
  cases he : a.taper i <;> simp [taperC,he]

set_option maxHeartbeats 1200000 in
theorem solo_eq (a : Model) (U : Point) (m n : Mass) :
    (solo a U.i (Model.sign U) m n).ev Coeff.val (1-|U.z|) |U.z|=
      (1+4*|U.z|)^4*a.rule.cross U (realMass m) (realMass n) := by
  rw [solo,lift_eq _ _ _ _ (abs_nonneg _)]
  apply congrArg ((1+4*|U.z|)^4*·)
  unfold constantPart linearPart
  simp only [quart_scale,quart_add,quart_sub,quart_const,
    quart_elevated,main,flowTerm,half_val,Coeff.val_add,Coeff.val_mul,Coeff.val_sub,
    aC_val,weightC_val,gRC_val,gLC_val,lCoeff_val,Coeff.val_num,Nat.cast_one]
  unfold Rule.cross Rule.first Trial.cost Trial.body Trial.p Trial.Q Trial.b
  simp only [Model.rule,Model.trial,Model.tariff,realMass,←taper_mul,sq_abs]
  linear_combination (a.scale.val*(n U.i).val*
    (b4 (a.left U.i (Model.sign U)) (tau |U.z|)-
      b4 (a.right U.i (Model.sign U)) (tau |U.z|))/2) * pm_mul U

end KuramotoCore.Round12.SmallArc.Scalar
end

#print axioms KuramotoCore.Round12.SmallArc.Scalar.solo_eq
