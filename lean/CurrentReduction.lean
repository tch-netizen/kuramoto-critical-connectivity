import CurrentPolytope
import ConeRootBand

noncomputable section
namespace KuramotoCore.Round12.Current
open QuarterKernel QuarterKernel.WeakTangent WeakStray Real

variable {n : ℕ} {G : Graph n}

def Residual (G : Graph n) (D x y z : ℝ) : Prop :=
  weakDeficit weakShiftRadius<D ∧ D<1/10 ∧
    Region G S7Explicit.mu0 (1-D) x y z ∧ Polytope D x y z

/-- A putative counterexample gives *actual sector counts*, in the
    gauge of a fourth-order resultant, in one of two linear regions. -/
theorem residual_of_valid (hn : 0<n) (G : Graph n)
    (hd : S7Explicit.mu0*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    {θ : Phase n} (hl : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (hp : hard.Valid) :
    ∃D x y z, Residual G D x y z ∧ sqrt (orderNormSq (fun i=>4*θ i))=(1-D)*(n:ℝ) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  obtain ⟨⟨_,_,_,_,_,_,hu⟩,_,hv,h₁⟩ := narrowWitness_of_closed_degree hn G hd hl hns
  let R := sqrt (orderNormSq (fun i=>4*θ i))/(n:ℝ)
  have hr : 9/10<R := (lt_div_iff₀ hn').mpr hv
  have hr' : R<1-weakDeficit weakShiftRadius := (div_lt_iff₀ hn').mpr hu
  have hr₁ : R≤1 := by linarith only [hr',absolute_quarter_deficit_pos]
  have hm : (6929/10000:ℝ)≤S7Explicit.mu0 := by linarith only [S7Explicit.mu0_bounds.1]
  have hm' : S7Explicit.mu0≤6930/10000 := by linarith only [S7Explicit.mu0_bounds.2]
  have he : sqrt (orderNormSq (fun i=>4*θ i))=R*(n:ℝ) :=
    (div_mul_cancel₀ _ hn'.ne').symm
  obtain ⟨x,y,z,hw⟩ := region_of_minimum hn G hl hns hd hm hm' he hr.le h₁ hp
  obtain ⟨u,v,w,hh,hq⟩ := hw.orient hn hm hd hr.le hr₁
  refine ⟨1-R,u,v,w,⟨by linarith only [hr'],by linarith only [hr],?_,hq⟩,?_⟩
  · rwa [sub_sub_cancel]
  · rwa [sub_sub_cancel]

theorem Residual.witness {D x y z : ℝ} (h : Residual G D x y z) :
    ∃θ : Phase n, IsLocalMinimum G θ ∧ ¬Synchronous θ := by
  obtain ⟨θ,_,hl,hns,_⟩ := h.2.2.1.1
  exact ⟨θ,hl,hns⟩

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.residual_of_valid
