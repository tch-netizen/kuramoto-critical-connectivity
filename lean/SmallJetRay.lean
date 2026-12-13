import SmallJetFirst
import SmallArcPairEval

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc SmallSign

namespace Jet

open First (constFn arg)

def eps (s : Bool) : ℝ := if s then -1 else 1
def ray (a : Model) (i : Tag) (x r : ℝ) := a.spot i (r*x)
def zFac (i : Tag) (x r : ℝ) := eps i.2*(2*(20711/50000)*x)/denP (r*x)

theorem ray_mem {x r : ℝ} (hx : x∈unit) (hr : r∈unit) : r*x∈unit :=
  ⟨mul_nonneg hr.1 hx.1,(mul_le_of_le_one_right hr.1 hx.2).trans hr.2⟩

theorem ray_z (a : Model) (i : Tag) (x r : ℝ) :
    (ray a i x r).z=r*zFac i x r := by
  change chartZ i.2 (r*x)=_
  unfold chartZ chartH zFac eps
  split <;> ring

theorem ray_U (a : Model) (i : Tag) (x : ℝ) : (ray a i x 0).U=1 := by
  rw [Node.U,ray_z]
  norm_num

theorem ray_iu3 (a : Model) (i : Tag) (x : ℝ) : (ray a i x 0).iu3=1 := by
  change 1/(chartU (0*x))^3=1
  norm_num [chartU,denP,denQ]

theorem ray_T (a : Model) (i : Tag) (x : ℝ) :
    (ray a i x 0).T a.trial=a.trial.k i.1 := by
  rw [Node.T,ray_z,zero_mul,zero_smul,sub_zero]
  rfl

theorem zFac_zero (i : Tag) (x : ℝ) : zFac i x 0=eps i.2*(2*(20711/50000)*x) := by
  norm_num [zFac,denP]

theorem den_first (x : ℝ) : First (fun r=>denP (r*x)) ∧ First (fun r=>denQ (r*x)) ∧
    First (fun r=>denG (r*x)) := by
  have hx := arg.mul (constFn x)
  have sq := ((constFn (20711/50000)).mul hx).pow 2
  exact ⟨(constFn 1).sub sq,(constFn 1).add sq,
    ((constFn 1).add ((constFn 8).mul ((constFn (20711/50000)).mul hx))).sub sq⟩

theorem zFac_first (i : Tag) {x : ℝ} (hx : x∈unit) : First (zFac i x) := by
  apply (constFn _).div (den_first x).1
  intro r hr
  have hh := ray_mem hx hr
  exact (den_pos hh.1 hh.2).1.ne'

theorem poly_first (p : Pol) {x : ℝ} (hx : x∈unit) :
    First (fun r=>p.eval Coeff.val (r*x)) := by
  have hd (r : ℝ) (hr : r∈unit) := den_pos (ray_mem hx hr).1 (ray_mem hx hr).2
  induction p with
  | var => exact arg.mul (constFn x)
  | invP => exact (constFn 1).div (den_first x).1 (fun r hr=>(hd r hr).1.ne')
  | invQ => exact (constFn 1).div (den_first x).2.1 (fun r hr=>(hd r hr).2.1.ne')
  | invG => exact (constFn 1).div (den_first x).2.2 (fun r hr=>(hd r hr).2.2.ne')
  | ofScalar a => exact constFn a.val
  | num n => exact constFn n
  | mul _ _ hf hg => exact hf.mul hg
  | sub _ _ hf hg => exact hf.sub hg
  | add _ _ hf hg => exact hf.add hg
  | neg _ hf => exact hf.neg
  | pow _ n hf => exact hf.pow n

end Jet

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Jet.ray_z
#print axioms KuramotoCore.Round12.SmallArc.Jet.zFac_first
#print axioms KuramotoCore.Round12.SmallArc.Jet.poly_first
