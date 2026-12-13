import QuarticSpin
import OrderParameters

open scoped BigOperators
noncomputable section
namespace KuramotoCore.Round12.Quartic
open Projective

variable {n : ℕ}

def power (θ : Phase n) (k : ℤ) : ℝ :=
  (av fun x=>Real.cos (k*θ x))^2 + (av fun x=>Real.sin (k*θ x))^2

theorem power_nonneg (θ : Phase n) (k : ℤ) : 0≤power θ k :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem power_order (θ : Phase n) (k : ℤ) :
    power θ k=orderNormSq (fun x=>k*θ x)/(n:ℝ)^2 := by
  simp only [power,av,orderNormSq,cosOrder,sinOrder,div_pow,add_div]

theorem power_cos (θ : Phase n) (k : ℤ) :
    av (fun z=>av (fun w=>Real.cos (k*θ w-k*θ z)))=power θ k := by
  simp only [Real.cos_sub,av_add,av_mul',av_mul,power,pow_two]

theorem zero_spin (hn : 0<n) (θ : Phase n) (k : ℤ) :
    spin θ k true 0=(fun x=>Real.cos (k*θ x)) ∧
    spin θ k false 0=(fun x=>Real.sin (k*θ x)) := by
  constructor <;> funext x <;> simp [spin,arg,osc,av_const hn]

theorem moment_power (hn : 0<n) (G : Graph n) (θ : Phase n) (k : ℤ) :
    moment G θ false 0 0 (2*k)=power θ k := by
  simpa only [zero_add,(zero_spin hn θ k).1,(zero_spin hn θ k).2,power,pow_two] using
    moment_product G θ k 0 0

theorem angular_base (hn : 0<n) (W : Weight n) (hs : ∀x y,W x y=W y x)
    (θ : Phase n) (f : ℤ) : angular W θ 0 0 f=
      av (fun x=>av (fun y=>W x y*Real.cos (f*half θ x y))) := by
  rw [angular_cos W hs]
  simp [integrate,point,av_const hn]

theorem angular_diagonal (hn : 0<n) (W : Weight n) (hs : ∀x y,W x y=W y x)
    (θ : Phase n) (k f : ℤ) : angular W θ k k f=power θ k*angular W θ 0 0 f := by
  rw [angular_base hn W hs,angular_cos W hs]
  have hk (x y z w : Fin n) : point θ k x y z-point θ k x y w=k*θ w-k*θ z := by
    unfold point
    ring
  have h1 (x y : Fin n) :
      av (fun z=>av (fun w=>Real.cos (point θ k x y z-point θ k x y w)*Real.cos (f*half θ x y))) =
        power θ k*Real.cos (f*half θ x y) := by
    simp only [hk,av_mul',power_cos]
  unfold integrate
  simp_rw [h1]
  rw [← av_mul]
  refine av_congr fun x=>?_
  rw [← av_mul]
  exact av_congr fun y=>mul_left_comm _ _ _

theorem moment_square (hn : 0<n) (G : Graph n) (θ : Phase n) (k j : ℤ) :
    moment G θ false k k (2*j)=power θ k*power θ j := by
  rw [← moment_power hn G θ j,moment_angular,moment_angular]
  exact angular_diagonal hn _ (wt_symm G false) _ _ _

theorem power_le_one (hn : 0<n) (G : Graph n) (θ : Phase n) (k : ℤ) :
    power θ k≤1 := by
  rw [← moment_power hn G θ k]
  exact (le_abs_self _).trans (value_abs hn G θ _)

theorem angular_base_positive (hn : 0<n) (W : Weight n) (hs : ∀x y,W x y=W y x)
    (hw : ∀x y,0≤W x y) (θ : Phase n) :
    Positive (fun i j : ℤ=>angular W θ 0 0 (2*(i-j))) := by
  let F := fun (x y : Fin n) (i : ℤ)=>2*(i:ℝ)*half θ x y
  let K := fun x y (i j : ℤ)=>W x y*(Real.cos (F x y i)*Real.cos (F x y j)+
    Real.sin (F x y i)*Real.sin (F x y j))
  have h (x y : Fin n) : Positive (K x y) :=
    ((pos_rank (fun i=>Real.cos (F x y i))).add (pos_rank (fun i=>Real.sin (F x y i)))).mul (hw x y)
  apply pos_congr (pos_av (fun x i j=>av (fun y=>K x y i j)) (fun x=>pos_av (K x) (h x)))
  intro i j
  rw [angular_base hn W hs]
  refine av_congr (fun x=>av_congr (fun y=>?_))
  simp only [K,← Real.cos_sub,F]
  push_cast
  congr 2
  ring

end KuramotoCore.Round12.Quartic
end

#print axioms KuramotoCore.Round12.Quartic.angular_diagonal
