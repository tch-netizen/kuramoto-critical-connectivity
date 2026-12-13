import NearQuarterPhysicalRepair
import NearQuarterSingleSupport

open scoped BigOperators

namespace KuramotoCore.Round12.TinyTrial

theorem nonsynchronous_uniform_goodSet_surjective {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (μ ε : ℝ) (hμ : 347/500≤μ) (hε : 0<ε) (hsmall : ε≤1/48000)
    (hu : ∀ a,|u a|≤ε)
    (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1) :
    ∀ l,∃ a,a∈oppositeGoodSet G j ε ∧ j a=l := by
  classical
  let B := oppositeGoodSet G j ε
  have hbad : ((outside B).card : ℝ)≤3*ε*(n : ℝ) :=
    localMinimum_goodSet_card hn G h α j m u hθ ε hε (by linarith only [hsmall]) hu
  have hbal : ∀ a∈B,|mainWeight G B j a (j a+1)-mainWeight G B j a (j a+3)|≤5*ε*(n : ℝ) := by
    intro a _ha
    have hh := localMinimum_uniform_frozen_torque_bound G h α B j m u hθ ε hu a
    have hc : (B.card : ℝ)≤n := by
      exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
    have hm := mul_le_mul_of_nonneg_left hc (show 0≤2*ε by positivity)
    nlinarith only [hh,hbad,hm]
  rcases nearQuarter_support_dichotomy hn G B j μ ε
    (by linarith only [hμ,hsmall]) hdegree (oppositeGoodSet_row G j ε) hbad hbal with hall|hone
  · exact hall
  · obtain ⟨l,hl⟩ := hone
    exact False.elim (hns (localMinimum_single_retained_quarter_synchronous hn G h α B j m u hθ
      μ ε hμ hε.le hsmall hu hdegree hbad l hl))

/-- Finite quantitative parent repair for every nonsynchronous physical local
minimum with explicit uniform quarter localization. No support or regularity
assumption is needed beyond that localization. This is not a global bound. -/
theorem nonsynchronous_uniform_physical_quarter_repair {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (μ ε : ℝ) (hμ : 347/500≤μ) (hε : 0<ε) (hsmall : ε≤1/48000)
    (hu : ∀ a,|u a|≤ε)
    (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1) :
    let B := oppositeGoodSet G j ε
    ((outside B).card : ℝ)≤3*ε*(n : ℝ) ∧
    ∃ (F : ℝ) (t : (l : Fin 4) → retainedQuarterVertices B j l → ℝ)
      (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ),
      (∀ l,(∑ a,t l a)=F) ∧
      (∀ l a b,0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
        (1-48000*ε)*edge G a.val b.val≤V l a b) ∧
      (∀ l a,(∑ b,V l a b)=(1-24000*ε)*t l a) ∧
      (∀ l b,(∑ a,V l a b)=(1-24000*ε)*t (l+1) b) :=
  uniform_physical_quarter_repair hn G h α j m u hθ μ ε hμ hε hsmall hu hdegree
    (nonsynchronous_uniform_goodSet_surjective hn G h hns α j m u hθ μ ε hμ hε hsmall hu hdegree)

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.nonsynchronous_uniform_goodSet_surjective
#print axioms KuramotoCore.Round12.TinyTrial.nonsynchronous_uniform_physical_quarter_repair
