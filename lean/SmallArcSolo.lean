import SmallArcAlgebra

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc

theorem uz {U : Point} (hu : U.Valid) : U.u*U.z=U.x :=
  mul_div_cancel₀ _ hu.pos.ne'

theorem unit_z {U : Point} (hu : U.Valid) : U.u^2*(1+U.z^2)=1 := by
  rw [mul_add,mul_one,←mul_pow,uz hu,hu.circ]

namespace Trial
variable (t : Trial) {U : Point}

def disp (U : Point) := t.f U-basis U.i
def normD (U : Point) := t.dot (t.disp U) (t.disp U)

theorem disp_T (hu : U.Valid) : t.disp U=(U.u*U.x) • t.T U := by
  have h1 : U.u^2*U.z=U.u*U.x := by rw [sq,mul_assoc,uz hu]
  have h2 : U.u*U.x*U.z=U.x^2 := by rw [mul_right_comm,uz hu,sq]
  rw [disp,f,r,T,smul_add,smul_sub,smul_smul,smul_smul,h1,h2]
  rw [show U.u^2=1-U.x^2 by linarith only [hu.circ],sub_smul,one_smul]
  abel

theorem x_disp (hu : U.Valid) : U.x • t.disp U=U.D • t.T U := by
  rw [t.disp_T hu,smul_smul]
  congr 1
  unfold Point.D
  ring

theorem u_disp (hu : U.Valid) :
    U.u • t.disp U=U.x • t.k U.i-U.D • t.r U := by
  have h1 : U.u*U.u^2=U.u-U.D := by
    unfold Point.D
    linear_combination U.u*hu.circ
  rw [disp,f,smul_sub,smul_smul,h1,sub_smul,r,smul_add,smul_smul,uz hu]
  abel

theorem normD_eq (hu : U.Valid) :
    t.normD U=(U.u*U.x)^2*t.dot (t.T U) (t.T U) := by
  rw [normD,t.disp_T hu,dot_mul,dot_mul']
  ring

theorem QI (ht : t.Sane) (U : Point) :
    t.Q U+U.z*t.I U=2*(1+U.z^2)+t.dot (t.T U) (t.T U) := by
  have he := t.weight_sum ht U.i
  unfold weight at he
  unfold Q I T a weight
  simp only [dot_sub,dot_sub',dot_mul,dot_mul']
  rw [dot_comm t (t.k U.i) (basis U.i)]
  linear_combination U.z^2*he

theorem force_eq (hu : U.Valid) :
    t.force U=2*U.z-U.x^2*t.I U+U.z*t.normD U := by
  rw [force,t.normD_eq hu,←uz hu]
  ring

theorem cancel_I (hu : U.Valid) :
    U.x*t.normD U-U.u*t.force U=U.D*t.I U-2*U.x := by
  rw [t.force_eq hu,Point.D]
  linear_combination (-2-t.normD U)*uz hu

theorem cancel_Q (ht : t.Sane) (hu : U.Valid) :
    U.u*t.normD U+U.x*t.force U=U.D*t.Q U := by
  have he : t.normD U+2*U.x^2=U.u*U.D*t.Q U+U.x*U.D*t.I U := by
    rw [t.normD_eq hu,Point.D]
    linear_combination -U.u^2*U.x^2*t.QI ht U -
      2*U.x^2*unit_z hu+U.u*U.x^2*t.I U*uz hu
  apply mul_left_cancel₀ hu.pos.ne'
  linear_combination he+t.normD U*hu.circ-U.x*t.cancel_I hu

end Trial
end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Trial.cancel_I
#print axioms KuramotoCore.Round12.SmallArc.Trial.cancel_Q
