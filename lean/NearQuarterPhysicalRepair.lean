import NearQuarterRepair

open scoped BigOperators

namespace KuramotoCore.Round12.TinyTrial

/-- A uniformly localized physical local minimum above.694 has an exact
finite weighted quarter parent after a controlled trim and edge deletion.
Every retained quarter must be nonempty; this hypothesis is not hidden. -/
theorem uniform_physical_quarter_repair {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ)
    (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (μ ε : ℝ) (hμ : 347/500≤μ) (hε : 0<ε) (hsmall : ε≤1/48000)
    (hu : ∀ a,|u a|≤ε)
    (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1)
    (hrep : ∀ l,∃ a,a∈oppositeGoodSet G j ε ∧ j a=l) :
    let B := oppositeGoodSet G j ε
    ((outside B).card : ℝ)≤3*ε*(n : ℝ) ∧
    ∃ (F : ℝ) (t : (l : Fin 4) → retainedQuarterVertices B j l → ℝ)
      (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ),
      (∀ l,(∑ a,t l a)=F) ∧
      (∀ l a b,0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
        (1-48000*ε)*edge G a.val b.val≤V l a b) ∧
      (∀ l a,(∑ b,V l a b)=(1-24000*ε)*t l a) ∧
      (∀ l b,(∑ a,V l a b)=(1-24000*ε)*t (l+1) b) := by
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
  refine ⟨hbad,?_⟩
  exact retained_quarter_repair hn G B j μ ε hε.le
    (by linarith only [hsmall]) (by linarith only [hsmall,hμ])
    (by linarith only [hsmall,hμ]) hdegree hrep
    (oppositeGoodSet_row G j ε) hbad hbal

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.uniform_physical_quarter_repair
