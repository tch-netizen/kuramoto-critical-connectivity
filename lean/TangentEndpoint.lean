import EndpointQuarterSetup
import TangentIntegral
import WeakTangentLimits
import NearMuZeroProfile

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.WeakTangent
open QuarterRepair Round12.TinyTrial Round12.WeakStray

/-- Zero exceptional mass and zero quadratic offset force exact quarter
support on every vertex. A local minimum on this support synchronizes. -/
theorem tangent_zero_sync {n : ℕ} (hn : 0<n) (G : Graph n) [DecidableRel G.Adj]
    {ψ : Phase n} (hψ : IsLocalMinimum G ψ)
    (B : Finset (Fin n)) (α : ℝ) (j : Fin n→Fin 4) (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀ i,ψ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (M : ℝ) (hM : 0<M)
    (hdegree : ∀i,S7Explicit.mu0*(n:ℝ)≤(G.degree i:ℝ)+1)
    (he : externalMass M B=0) (hv : total M B t 2=0) :
    Synchronous ψ := by
  have he' : ((outside B).card:ℝ)=0 :=
    (div_eq_zero_iff.mp he).resolve_right hM.ne'
  have hne : (outside B).card=0 := by exact_mod_cast he'
  have huniv : B=Finset.univ := by
    ext i
    have hmi : i∉outside B := by simp [Finset.card_eq_zero.mp hne]
    simpa only [outside,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not,iff_true] using hmi
  have ht : (∑i∈B,(t i)^2)=0 := (div_eq_zero_iff.mp hv).resolve_right hM.ne'
  rw [huniv] at ht
  have hz (i : Fin n) : t i=0 := by
    have hh := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (fun a=>sq_nonneg (t a))).mp ht) i
    exact sq_eq_zero_iff.mp hh
  have hpre := dense_degree_preconnected hn G S7Explicit.mu0
    (by linarith only [S7Explicit.mu0_bounds.1]) hdegree
  apply QuarterSupport.synchronous_of_integer_quarter_lifts G hpre hψ α
    (fun i => ((j i).val : ℤ)+4*m i)
  intro i
  rw [hθ i,hz i]
  unfold QuarterSupport.angle
  push_cast
  ring

/-- An endpoint exclusion reduces to vanishing of the exterior mass and
the main squared displacement on the rotated critical mass neighborhood. -/
theorem tangent_endpoint {n : ℕ} (hn : 0<n) (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ)
    (hdegree : ∀i,S7Explicit.mu0*(n:ℝ)≤(G.degree i:ℝ)+1)
    (hdef : (n:ℝ)-Real.sqrt (orderNormSq (fun i=>4*θ i))≤weakDeficit weakShiftRadius*(n:ℝ))
    (hzero : ∀ (ψ : Phase n) (α : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4)
      (m : Fin n→ℤ) (t : Phase n) (M : ℝ),
      IsLocalMinimum G ψ → 0<B.card →
      (∀ i,ψ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ)) →
      0<M → (B.card:ℝ)=(3+d)*M → shift (masses M B j)≤1/10^30 →
      (∀i,S7Explicit.mu0*(n:ℝ)≤(G.degree i:ℝ)+1) →
      (∀ i∈B,|t i|≤weakShiftRadius/4) →
      ((outside B).card:ℝ)≤weakShiftRadius^2*(n:ℝ)/100 →
      ((∑ i∈B,|t i|)+((outside B).card:ℝ))/(n:ℝ)≤
        (1/800000)*(weakFar weakShiftRadius)^3/10000000 →
      (∀ e∈outside B,weakFar weakShiftRadius≤Real.cos (ψ e-α)^2 ∧
        weakFar weakShiftRadius≤Real.sin (ψ e-α)^2) →
      (∑i∈B,t i)=0 → externalMass M B=0 ∧ total M B t 2=0) :
    Synchronous θ := by
  by_contra hns
  obtain ⟨ψ,α,B,j,m,t,hψ,hns',hB,hθ,hz,ht,hβ,htorque,hfar,hshape⟩ :=
    endpoint_quarter_setup hn G h hns hdegree hdef
  let M := (B.card:ℝ)/(3+d)
  have hb : (0:ℝ)<B.card := by exact_mod_cast hB
  have hd : 0<3+d := by linarith only [d_pos]
  have hM : 0<M := div_pos hb hd
  have hnB : (B.card:ℝ)=(3+d)*M := (mul_div_cancel₀ _ hd.ne').symm
  have hshift : shift (masses M B j)≤1/10^30 := shift_le _ _ hshape
  obtain ⟨he,hv⟩ := hzero ψ α B j m t M hψ hB hθ hM hnB hshift hdegree ht hβ htorque hfar hz
  exact hns' (tangent_zero_sync hn G hψ B α j m t hθ M hM hdegree he hv)

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.tangent_zero_sync
#print axioms KuramotoCore.QuarterKernel.WeakTangent.tangent_endpoint
