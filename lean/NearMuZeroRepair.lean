import NearMuZeroSupport

open scoped BigOperators

namespace KuramotoCore.Round12.TinyTrial

theorem uniform_goodSet_balance {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/50) (hu : ∀ a,|u a|≤ε) :
    ∀ a∈oppositeGoodSet G j ε,
      |mainWeight G (oppositeGoodSet G j ε) j a (j a+1)-
        mainWeight G (oppositeGoodSet G j ε) j a (j a+3)|≤5*ε*(n : ℝ) := by
  intro a _ha
  let B := oppositeGoodSet G j ε
  have hbad := localMinimum_goodSet_card hn G h α j m u hθ ε hε hsmall hu
  have hh := localMinimum_uniform_frozen_torque_bound G h α B j m u hθ ε hu a
  have hc : (B.card : ℝ)≤n := by
    exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
  have hm := mul_le_mul_of_nonneg_left hc (show 0≤2*ε by positivity)
  nlinarith only [hh,hbad,hm]

theorem nonsynchronous_goodSet_surjective_06929 {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (μ ε : ℝ) (hμ : 6929/10000≤μ) (hε : 0<ε) (hsmall : ε≤1/48000)
    (hu : ∀ a,|u a|≤ε) (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1) :
    ∀ l,∃ a,a∈oppositeGoodSet G j ε ∧ j a=l := by
  let B := oppositeGoodSet G j ε
  have hbad := localMinimum_goodSet_card hn G h α j m u hθ ε hε (by linarith only [hsmall]) hu
  have hbal := uniform_goodSet_balance hn G h α j m u hθ ε hε (by linarith only [hsmall]) hu
  rcases nearQuarter_support_dichotomy hn G B j μ ε
    (by linarith only [hμ,hsmall]) hdegree (oppositeGoodSet_row G j ε) hbad hbal with hall|hone
  · exact hall
  · obtain ⟨l,hl⟩ := hone
    exact False.elim (hns (localMinimum_single_retained_quarter_synchronous_069 hn G h α B j m u hθ
      μ ε (by linarith only [hμ]) hε.le hsmall hu hdegree hbad l hl))

/-- The finite repair already applies belowmu0: its cutoff.6929 leaves the
conjectured algebraic endpoint inside the scope of this local construction. -/
theorem nonsynchronous_uniform_repair_06929 {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (μ ε : ℝ) (hμ : 6929/10000≤μ) (hε : 0<ε) (hsmall : ε≤1/48000)
    (hu : ∀ a,|u a|≤ε) (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1) :
    let B := oppositeGoodSet G j ε
    ((outside B).card : ℝ)≤3*ε*(n : ℝ) ∧
    ∃ (F : ℝ) (t : (l : Fin 4) → retainedQuarterVertices B j l → ℝ)
      (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ),
      (∀ l,(∑ a,t l a)=F) ∧
      (∀ l a b,0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
        (1-48000*ε)*edge G a.val b.val≤V l a b) ∧
      (∀ l a,(∑ b,V l a b)=(1-24000*ε)*t l a) ∧
      (∀ l b,(∑ a,V l a b)=(1-24000*ε)*t (l+1) b) := by
  let B := oppositeGoodSet G j ε
  have hbad := localMinimum_goodSet_card hn G h α j m u hθ ε hε (by linarith only [hsmall]) hu
  have hbal := uniform_goodSet_balance hn G h α j m u hθ ε hε (by linarith only [hsmall]) hu
  have hrep := nonsynchronous_goodSet_surjective_06929 hn G h hns α j m u hθ μ ε hμ hε hsmall hu hdegree
  refine ⟨hbad,?_⟩
  exact retained_quarter_repair hn G B j μ ε hε.le
    (by linarith only [hsmall]) (by linarith only [hsmall,hμ])
    (by linarith only [hsmall,hμ]) hdegree hrep
    (oppositeGoodSet_row G j ε) hbad hbal

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.nonsynchronous_uniform_repair_06929
