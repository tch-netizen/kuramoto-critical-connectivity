import QuarticSpin

open scoped BigOperators
noncomputable section
namespace KuramotoCore.Round12.Quartic
open Projective

variable {n : ℕ}

def edgeCos (G : Graph n) (θ : Phase n) (x y : Fin n) : ℝ :=
  closedEdge G x y * Real.cos (θ x-θ y)

theorem edgeCos_symm (G : Graph n) (θ : Phase n) (x y : Fin n) :
    edgeCos G θ x y=edgeCos G θ y x := by
  rw [edgeCos,edgeCos,closedEdge_symm G x y,← Real.cos_neg,neg_sub]

theorem lap_test (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ) (v : Phase n) :
    0≤av (fun x=>av (fun y=>edgeCos G θ x y*(v x-v y)^2)) := by
  simp only [av,← Finset.sum_div,edgeCos,mul_assoc,PhysicalDual.closed_trial_sum]
  exact div_nonneg (div_nonneg (mul_nonneg (by norm_num)
    (localMinimum_hessian_nonneg G h v)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

variable {α : Type}

def lap (G : Graph n) (θ : Phase n) (F : α → Phase n) (i j : α) : ℝ :=
  av fun x=>av fun y=>edgeCos G θ x y*((F i x-F i y)*(F j x-F j y))

theorem lap_positive (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    (F : α → Phase n) : Positive (lap G θ F) := by
  constructor
  · intro i j
    exact av_congr (fun x=>av_congr (fun y=>by rw [mul_comm (F i x-F i y)]))
  intro w
  let v : Phase n := fun x=>lin w fun i=>F i x
  have ht := lap_test G h v
  simp only [v,pow_two] at ht
  unfold lap
  simp only [bil,lin_av,lin_mul,lin_mul',lin_sub]
  exact ht

def gap (G : Graph n) (θ : Phase n) (h i j : ℤ) (x y : Fin n) : ℝ :=
  edgeCos G θ x y*(corr θ h i j x x-corr θ h i j x y)

theorem gap_pair (G : Graph n) (θ : Phase n) (h i j : ℤ) :
    av (fun x=>av (fun y=>gap G θ h i j x y+gap G θ h i j y x))=
    lap G θ (spin θ h true) i j+lap G θ (spin θ h false) i j := by
  unfold lap
  rw [← av_add]
  apply av_congr
  intro x
  rw [← av_add]
  apply av_congr
  intro y
  simp only [gap,corr,edgeCos_symm G θ y x]
  ring

def hessKernel (G : Graph n) (θ : Phase n) (h i j : ℤ) : ℝ :=
  moment G θ true i j (i-j-2)-moment G θ true i j (i+j+2*h-2)+
  moment G θ true i j (i-j+2)-moment G θ true i j (i+j+2*h+2)

theorem hess_eq (G : Graph n) (θ : Phase n) (h i j : ℤ) :
    hessKernel G θ h i j=
    lap G θ (spin θ h true) i j+lap G θ (spin θ h false) i j := by
  have he : av (fun x=>av (fun y=>gap G θ h i j y x))=
      av (fun x=>av (fun y=>gap G θ h i j x y)) := av_comm _
  rw [← gap_pair]
  simp only [av_add,he]
  have hd (a b c d : ℝ) : a-b+c-d=(a+c)-(b+d) := by ring
  rw [hessKernel,hd]
  simp only [moment_angular]
  rw [angular_shift,angular_shift,angular_self _ θ h,angular_product]
  rw [← av_sub,← av_add]
  apply av_congr
  intro x
  rw [← av_sub,← av_add]
  apply av_congr
  intro y
  change closedEdge G x y * (2*Real.cos (θ x-θ y))*corr θ h i j x x -
    closedEdge G x y * (2*Real.cos (θ x-θ y))*corr θ h i j x y = _
  unfold gap edgeCos
  ring

theorem hess_positive (G : Graph n) {θ : Phase n} (hmin : IsLocalMinimum G θ) (h : ℤ) :
    Positive (hessKernel G θ h) :=
  pos_congr ((lap_positive G hmin (spin θ h true)).add
    (lap_positive G hmin (spin θ h false))) (hess_eq G θ h)

end KuramotoCore.Round12.Quartic
end

#print axioms KuramotoCore.Round12.Quartic.hess_positive
