import SectorChart

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Real Current

/-- One signed half of a quarter sector, parameterized by the nonnegative
    tangent of half the offset. Both signs may be tested at zero. -/
structure Ray where
  k : Fin 4
  neg : Bool
  r : ℝ

def Ray.inside (a : Ray) := 0≤a.r ∧ a.r≤20711/50000
def Ray.sign (a : Ray) : ℝ := if a.neg then -1 else 1
def Ray.half (a : Ray) : Fin 8 :=
  ⟨2*a.k.val+(if a.neg then 1 else 0),by split <;> omega⟩
def Ray.C (a : Ray) := (1-a.r^2)/(1+a.r^2)
def Ray.S (a : Ray) := a.sign*(2*a.r/(1+a.r^2))
def Ray.z (a : Ray) := 3*(2*a.r)/(1-a.r^2+2*(2*a.r))
def Ray.D (a : Ray) := (a.S*a.C)^2
def Ray.cs (a : Ray) := ![a.C,-a.S,-a.C,a.S] a.k
def Ray.sn (a : Ray) := ![a.S,a.C,-a.S,-a.C] a.k

def Ray.energy (a : Ray) (i : Fin 15) : ℝ :=
  if i.val+1=a.k.val then 1
  else if i.val=3+a.k.val then a.S*a.C
  else if i.val=7+a.k.val then a.S^2
  else if i.val=11+a.k.val then a.sign*a.D
  else 0

def Ray.correction (a : Ray) (i : Fin 16) : ℝ :=
  if i.val=a.k.val then a.S*a.C*(a.C^2-a.S^2)
  else if i.val=4+a.half.val then a.D
  else if i.val=12+a.k.val then a.sign*a.z*a.D
  else 0

def Arg.ray (x : Arg) : Ray := ⟨x.k,decide (x.S<0),x.r⟩

variable (x : Arg)

theorem ray_sign : x.ray.sign=x.sign := by simp [Arg.ray,Ray.sign,Arg.sign]
theorem ray_half : x.ray.half=x.half := by
  apply Fin.ext
  simp [Ray.half,Arg.ray,Arg.half]

theorem ray_cos : x.ray.C=x.C := x.components.1.symm
theorem ray_sin : x.ray.S=x.S := by
  unfold Ray.S
  rw [ray_sign]
  exact (congrArg (x.sign * ·) x.components.2.symm).trans x.signed.symm

theorem ray_z : x.ray.z=x.z := x.parameter.2.symm
theorem ray_D : x.ray.D=x.D := by
  unfold Ray.D
  rw [ray_sin,ray_cos,x.fourth.1]

theorem ray_cs : x.ray.cs=cos x.u := by
  unfold Ray.cs
  rw [ray_cos,ray_sin]
  exact x.rotate.1.symm

theorem ray_sn : x.ray.sn=sin x.u := by
  unfold Ray.sn
  rw [ray_cos,ray_sin]
  exact x.rotate.2.symm

theorem ray_energy : x.ray.energy=x.energy := by
  funext i
  unfold Ray.energy
  rw [ray_cos,ray_sin,ray_sign,ray_D]
  rfl

theorem ray_correction : x.ray.correction=x.correction := by
  funext i
  unfold Ray.correction
  rw [ray_cos,ray_sin,ray_sign,ray_D,ray_z,ray_half,←x.fourth.2]
  rfl

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.ray_correction
