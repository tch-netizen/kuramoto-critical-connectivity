import SectorData

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Real QuarterSupport

def Arg.r (x : Arg) := |x.S|/(1+x.C)

theorem Arg.circle (x : Arg) : x.S^2+x.C^2=1 := sin_sq_add_cos_sq _

theorem Arg.range (x : Arg) : 0≤x.r ∧ x.r≤20711/50000 := by
  have hc := x.bounds.2
  have hs := x.bounds.1
  have hl : |x.S|≤70711/100000 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at h
    exact le_of_sq_le_sq (by rw [sq_abs]; linarith only [x.circle,h]) (by norm_num)
  have hh : 0<1+x.C := by positivity
  exact ⟨div_nonneg (abs_nonneg _) hh.le,(div_le_iff₀ hh).mpr (by linarith only [hs,hl])⟩

theorem Arg.components (x : Arg) :
    x.C=(1-x.r^2)/(1+x.r^2) ∧ |x.S|=2*x.r/(1+x.r^2) := by
  have hc := x.bounds.2
  have hd : 0<1+x.C := by positivity
  have h₁ : 1+x.r^2=2/(1+x.C) := by
    unfold Arg.r
    field_simp
    linear_combination (1+x.C)*x.circle
  have h₂ : 1-x.r^2=2*x.C/(1+x.C) := by
    rw [show 1-x.r^2=2-(1+x.r^2) by ring,h₁]
    field_simp
    ring
  rw [h₁,h₂]
  unfold Arg.r
  constructor <;> field_simp

theorem Arg.signed (x : Arg) : x.S=x.sign*|x.S| := by
  unfold Arg.sign
  split
  · rename_i h
    rw [abs_of_neg h]
    ring
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h),one_mul]

theorem Arg.parameter (x : Arg) :
    0<1-x.r^2+2*(2*x.r) ∧ x.z=3*(2*x.r)/(1-x.r^2+2*(2*x.r)) := by
  have hr := x.range
  have hh : 0<1-x.r^2+2*(2*x.r) := by
    nlinarith only [hr.1,hr.2]
  refine ⟨hh,?_⟩
  unfold Arg.z
  rw [x.components.1,x.components.2,←mul_div_assoc,←mul_div_assoc,←add_div,div_div_div_cancel_right₀]
  positivity

theorem Arg.rotate (x : Arg) :
    cos x.u=![x.C,-x.S,-x.C,x.S] x.k ∧ sin x.u=![x.S,x.C,-x.S,-x.C] x.k := by
  have hc := cos_add (angle x.k) (x.u-angle x.k)
  have hs := sin_add (angle x.k) (x.u-angle x.k)
  rw [add_sub_cancel,(angle_trig x.k).1,(angle_trig x.k).2] at hc hs
  rw [hc,hs]
  unfold Arg.C Arg.S
  generalize x.k=k
  fin_cases k <;> norm_num [quarterCos,quarterSin]

theorem Arg.fourth (x : Arg) :
    x.D=(x.S*x.C)^2 ∧ sin (4*x.u)/4=x.S*x.C*(x.C^2-x.S^2) := by
  unfold Arg.D
  rw [show 4*x.u=2*(2*x.u) by ring,sin_two_mul (2*x.u),sin_two_mul x.u,
    cos_two_mul' x.u,x.rotate.1,x.rotate.2]
  generalize x.k=k
  fin_cases k <;> norm_num <;> constructor <;> ring

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.Arg.parameter
#print axioms KuramotoCore.Round12.SectorTrial.Arg.fourth
