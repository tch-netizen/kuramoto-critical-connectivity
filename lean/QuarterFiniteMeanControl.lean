import QuarterRepairedMeans

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

/-- Finite physical PSD controls all repaired degree-weighted means, with an
explicit error. It does not identify them exactly at positive phase width. -/
theorem physical_repaired_weighted_means_close {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0≤ε) (hsmall : ε≤1/50) (hu : ∀ a,|u a|≤ε)
    (V : (l : Fin 4) → retainedQuarterVertices (oppositeGoodSet G j ε) j l →
      retainedQuarterVertices (oppositeGoodSet G j ε) j (l+1) → ℝ)
    (hV : ∀ l a b,V l a b≤edge G a.val b.val)
    (hretain : ∀ l a b,(1-48000*ε)*edge G a.val b.val≤V l a b)
    (hbalance : ∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c) :
    ∀ l k,|repairedWeightedMean (oppositeGoodSet G j ε) j u V l-
      repairedWeightedMean (oppositeGoodSet G j ε) j u V k|≤
      960160*ε*(n : ℝ)*(∑ a,|u a|) := by
  let M := repairedWeightedMean (oppositeGoodSet G j ε) j u V
  let e := fun l => quarterCurvature G θ j l (l+1)-(M l-M (l+1))
  let E := 96016*ε*(n : ℝ)*(∑ a,|u a|)
  have herr : ∀ l,|e l|≤E := fun l =>
    physical_repaired_mean_error hn G h α j m u hθ ε hε hsmall hu V hV hretain hbalance l
  have he0 : M 0-M 1+e 0=quarterCurvature G θ j 0 1 := by
    change M 0-M 1+(quarterCurvature G θ j 0 1-(M 0-M 1))=_
    ring
  have he1 : M 1-M 2+e 1=quarterCurvature G θ j 1 2 := by
    change M 1-M 2+(quarterCurvature G θ j 1 2-(M 1-M 2))=_
    ring
  have he2 : M 2-M 3+e 2=quarterCurvature G θ j 2 3 := by
    change M 2-M 3+(quarterCurvature G θ j 2 3-(M 2-M 3))=_
    ring
  have he3 : M 3-M 0+e 3=quarterCurvature G θ j 3 0 := by
    change M 3-M 0+(quarterCurvature G θ j 3 0-(M 3-M 0))=_
    ring
  have hPS := physical_quarter_cycle_psd G h α j m u hθ (fun a => (hu a).trans hsmall)
  have hmeans := approximate_weighted_means M e E herr (by
    intro v0 v1 v2 v3
    rw [he0,he1,he2,he3]
    exact hPS v0 v1 v2 v3)
  intro l k
  have hh := hmeans l k
  change |M l-M k|≤960160*ε*(n : ℝ)*(∑ a,|u a|)
  dsimp [E] at hh
  nlinarith only [hh]

/-- A concrete parent with quantitative weighted-mean control exists for
every uniformly localized nonsynchronous physical local minimum above.694.
This remains a local reduction with an explicit positive-width error. -/
theorem exists_physical_repaired_means {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (μ ε : ℝ) (hμ : 347/500≤μ) (hε : 0<ε) (hsmall : ε≤1/48000)
    (hu : ∀ a,|u a|≤ε) (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1) :
    let B := oppositeGoodSet G j ε
    ∃ V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ,
      (∀ l a b,0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
        (1-48000*ε)*edge G a.val b.val≤V l a b) ∧
      (∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c) ∧
      (∀ l k,|repairedWeightedMean B j u V l-repairedWeightedMean B j u V k|≤
        960160*ε*(n : ℝ)*(∑ a,|u a|)) := by
  obtain ⟨_,F,t,V,_ht,hV,hr,hc⟩ :=
    nonsynchronous_uniform_physical_quarter_repair hn G h hns α j m u hθ μ ε hμ hε hsmall hu hdegree
  have hb : ∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c := by
    intro l b
    rw [hc l b,hr (l+1) b]
  refine ⟨V,hV,hb,?_⟩
  exact physical_repaired_weighted_means_close hn G h α j m u hθ ε hε.le
    (by linarith only [hsmall]) hu V (fun l a b => (hV l a b).2.1)
    (fun l a b => (hV l a b).2.2) hb

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.exists_physical_repaired_means
