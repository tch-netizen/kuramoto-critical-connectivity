import QuarticPair
import PhaseBinQuotient

open scoped BigOperators
noncomputable section
namespace KuramotoCore.Round12.Quartic
open Projective

variable {n : ℕ}

def single (θ : Phase n) (i : ℤ) (x z : Fin n) : ℝ := i*(θ x-θ z)

def degreeKernel (W : Weight n) (θ : Phase n) (s : Bool) (i j : ℤ) : ℝ :=
  angular W θ i j (i-j)+pol s * angular W θ i (-j) (i+j)

theorem point_single (θ : Phase n) (i j : ℤ) (x y z w : Fin n) :
    point θ i x y z-point θ j x y w+((i:ℝ)-j)*half θ x y=
      single θ i x z-single θ j x w := by
  unfold point center half single
  ring

theorem degree_eq (W : Weight n) (θ : Phase n) (s : Bool) (i j : ℤ) :
    degreeKernel W θ s i j=
      av (fun x=>av (W x)*(2*(av fun z=>osc s (single θ i x z))*(av fun w=>osc s (single θ j x w)))) := by
  let F := fun x (_y : Fin n) z w=>2*osc s (single θ i x z)*osc s (single θ j x w)
  have hf : degreeKernel W θ s i j=integrate W F := by
    rw [degreeKernel,angular,angular,int_mul,int_add]
    apply int_congr
    intro x y z w
    have hm : wave θ i (-j) (i+j) x y z w=Real.cos (single θ i x z+single θ j x w) := by
      unfold wave point center half single
      push_cast
      congr 1
      ring
    rw [hm]
    simp only [wave,Int.cast_sub,point_single]
    exact osc_pair s _ _
  rw [hf]
  simp only [integrate,F,av_mul,av_mul']

theorem degree_positive (W : Weight n) (hW : ∀x,0≤av (W x)) (θ : Phase n)
    (s : Bool) : Positive (degreeKernel W θ s) := by
  let r := fun x i=>av fun z=>osc s (single θ i x z)
  have hp := pos_av (fun x i j=>av (W x)*(2*(r x i*r x j)))
    (fun x=>((pos_rank (r x)).mul (show (0:ℝ)≤2 by norm_num)).mul (hW x))
  apply pos_congr hp
  intro i j
  rw [degree_eq]
  simp only [r,mul_assoc]

theorem row_density (hn : 0<n) (G : Graph n) [DecidableRel G.Adj] (μ : ℝ)
    (hd : ∀ i,μ*(n:ℝ)≤(G.degree i:ℝ)+1)
    (i : Fin n) : 0≤av (fun j=>wt G true i j-μ*wt G false i j) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  simp only [wt,Bool.false_eq_true,↓reduceIte,mul_one,av_sub,av_const hn,sub_nonneg]
  exact (le_div_iff₀ hn').mpr (by rw [sum_closedEdge_eq_degree]; exact hd i)

theorem force_trig (a b : ℝ) :
    Real.cos (a+b)-Real.cos (a-b)=(-2*Real.sin a)*Real.sin b := by
  rw [Real.cos_add,Real.cos_sub]
  ring

theorem force_zero (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ) (i j : ℤ) :
    moment G θ true i j (i-j+2)-moment G θ true i j (i-j-2)=0 := by
  let F := fun x z w=>(-2)*Real.sin (single θ i x z-single θ j x w)
  have he : moment G θ true i j (i-j+2)-moment G θ true i j (i-j-2)=
      integrate (closedEdge G) (fun x y z w=>F x z w * Real.sin (θ x-θ y)) := by
    simp only [moment_angular,angular,int_sub]
    apply int_congr
    intro x y z w
    have hc := force_trig (single θ i x z-single θ j x w) (θ x-θ y)
    unfold wave
    dsimp only [F]
    rw [← hc]
    unfold point center half single
    push_cast
    congr 2 <;> ring
  rw [he]
  simp only [integrate,av_mul']
  have hh (x : Fin n) :
      av (fun y=>closedEdge G x y*((av (fun z=>av (F x z)))*Real.sin (θ x-θ y)))=0 := by
    simp_rw [mul_left_comm (closedEdge G x _) (av (fun z=>av (F x z))),av_mul]
    simp only [av,PhysicalDual.localMinimum_closed_row_force G h,zero_div,mul_zero]
  simp only [hh]
  simp [av]

end KuramotoCore.Round12.Quartic
end

#print axioms KuramotoCore.Round12.Quartic.force_zero
