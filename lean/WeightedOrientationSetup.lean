import WeightedOrientation
import MixedStraySetup

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray
open TinyTrial

/-- A weak fourth-harmonic deficit can be treated in a single ordered
coordinate system, including the retained set used for balanced repair. -/
theorem exists_ordered_weak_quarter_setup {n : ℕ} (hn : 0<n) (G : Graph n)
    {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (ε : ℝ) (hε : 0<ε) (hε1 : ε≤1/10000000000000000000000)
    (hdef : (n : ℝ)-Real.sqrt (orderNormSq (fun i=>4*θ i))≤weakDeficit ε*(n : ℝ)) :
    ∃ (ψ : Phase n) (α : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4) (m : Fin n→ℤ) (u : Phase n),
      IsLocalMinimum G ψ ∧ ¬Synchronous ψ ∧ 0<B.card ∧
      (∀ i,ψ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ)) ∧
      (∑ i∈B,u i)=0 ∧
      (∀ i∈B,|u i|≤ε/4) ∧
      ((outside B).card : ℝ)≤ε^2*(n : ℝ)/100 ∧
      ((∑ i∈B,|u i|)+((outside B).card : ℝ))/(n : ℝ)≤(1/800000)*(weakFar ε)^3/10000000 ∧
      (∀ e∈outside B,weakFar ε≤Real.cos (ψ e-α)^2 ∧ weakFar ε≤Real.sin (ψ e-α)^2) ∧
      (∀ l,(group (weakRetained G B j ε) j l).card≤(group (weakRetained G B j ε) j 0).card) ∧
      (group (weakRetained G B j ε) j 3).card≤(group (weakRetained G B j ε) j 1).card := by
  obtain ⟨α,B,j,m,u,hB,hθ,hz,hu,hb,hsmall,hfar⟩ :=
    weak_deficit_setup hn θ ε hε hε1 hdef
  obtain ⟨ψ,β,j',m',v,_,hψ,hns',hlift,hz',habs,hL,_,hfar',_,hmax,h13⟩ :=
    orient_weak_quarter_lifts G h hns α B j m u hθ hz ε (weakFar ε) hfar
  refine ⟨ψ,β,B,j',m',v,hψ,hns',hB,hlift,hz',?_,hb,?_,hfar',hmax,h13⟩
  · intro i hi
    rw [habs i]
    exact hu i hi
  · rwa [hL]

end KuramotoCore.Round12.WeakStray
#print axioms KuramotoCore.Round12.WeakStray.exists_ordered_weak_quarter_setup
