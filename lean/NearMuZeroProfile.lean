import NearMuZeroRepair
import QuarterRetainedProfile

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial

theorem nonsynchronous_offset_energy_pos {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (μ : ℝ) (hμ : 1/2<μ) (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1) :
    0<variance Finset.univ u := by
  have hnon : 0≤variance Finset.univ u := Finset.sum_nonneg (fun a _ => sq_nonneg (u a))
  by_contra hnpos
  have hz : variance Finset.univ u=0 := le_antisymm (le_of_not_gt hnpos) hnon
  have hu0 (a : Fin n) : u a=0 := by
    have hh := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (fun a => sq_nonneg (u a))).mp hz) a
    exact (sq_eq_zero_iff).mp hh
  have hpre := dense_degree_preconnected hn G μ hμ hdegree
  apply hns
  apply QuarterSupport.synchronous_of_integer_quarter_lifts G hpre h α
    (fun a => ((j a).val : ℤ)+4*m a)
  intro a
  rw [hθ a,hu0 a]
  unfold QuarterSupport.angle
  push_cast
  ring

/-- A nonzero, degree-controlled, weighted-centered finite parent profile
exists under uniform localization at every degree>=.6929. This is a finite
local interface; it asserts neither global localization nor exact exclusion. -/
theorem exists_nonzero_finite_parent_profile {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (μ ε : ℝ) (hμ : 6929/10000≤μ) (hε : 0<ε) (hsmall : ε≤1/1000000000)
    (hu : ∀ a,|u a|≤ε) (hzero : (∑ a,u a)=0)
    (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1) :
    let B := oppositeGoodSet G j ε
    ∃ (F : ℝ) (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ),
      (n : ℝ)^2/1024≤F ∧
      (∀ l a b,0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
        (1-48000*ε)*edge G a.val b.val≤V l a b) ∧
      (∀ l,(∑ a,repairedDegree B j V l a)=F) ∧
      (∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c) ∧
      (∀ l a,(n : ℝ)/64≤repairedDegree B j V l a ∧ repairedDegree B j V l a≤n) ∧
      (∀ l k,|repairedWeightedMean B j u V l-repairedWeightedMean B j u V k|≤
        960160*ε*(n : ℝ)*(∑ a,|u a|)) ∧
      (n : ℝ)*variance Finset.univ u/128≤repairedProfileEnergy B j u V F ∧
      0<repairedProfileEnergy B j u V F := by
  classical
  let B := oppositeGoodSet G j ε
  obtain ⟨hbad,F0,t,V,ht,hV,hr,hc⟩ := nonsynchronous_uniform_repair_06929 hn G h hns α j m u hθ
    μ ε hμ hε (by linarith only [hsmall]) hu hdegree
  let F := (1-24000*ε)*F0
  have hs : ∀ l,(∑ a,repairedDegree B j V l a)=F := by
    intro l
    change (∑ a,∑ b,V l a b)=F
    simp_rw [hr]
    rw [← Finset.mul_sum,ht l]
  have hb : ∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c := by
    intro l b
    rw [hc l b,hr (l+1) b]
  have hrep := nonsynchronous_goodSet_surjective_06929 hn G h hns α j m u hθ μ ε hμ hε
    (by linarith only [hsmall]) hu hdegree
  have hbal := uniform_goodSet_balance hn G h α j m u hθ ε hε (by linarith only [hsmall]) hu
  have hsize (l : Fin 4) : (n : ℝ)/16≤((group B j l).card : ℝ) := by
    have hh := nearQuarter_retained_group_lower G B j μ ε hdegree hrep
      (oppositeGoodSet_row G j ε) hbad l
    have hscalar : 33/16+6*ε≤3*μ := by linarith only [hμ,hsmall]
    have hm := mul_le_mul_of_nonneg_right hscalar (Nat.cast_nonneg n : (0 : ℝ)≤_)
    nlinarith only [hh,hm]
  have hdensity : ∀ a∈B,(5/8 : ℝ)*((group B j (j a+1)).card : ℝ)≤mainWeight G B j a (j a+1) := by
    intro a ha
    exact (nearQuarter_adjacent_density G B j μ ε (by linarith only [hμ,hsmall])
      hdegree hrep (oppositeGoodSet_row G j ε) hbad hbal a ha).1
  have hdeg := repaired_degree_bounds G B j ε (by linarith only [hsmall]) hsize hdensity V
    (fun l a b => (hV l a b).2.1) (fun l a b => (hV l a b).2.2)
  have hF := repaired_common_mass_lower B j V F hs hsize (fun l a => (hdeg l a).1)
  have hmean := physical_repaired_weighted_means_close hn G h α j m u hθ ε hε.le
    (by linarith only [hsmall]) hu V (fun l a b => (hV l a b).2.1)
    (fun l a b => (hV l a b).2.2) hb
  have henergy := physical_repaired_profile_energy_lower hn G h α j m u hθ ε hε hsmall hu hzero
    V F hF hs (fun l a => (hdeg l a).1) (fun l a b => (hV l a b).2.1)
    (fun l a b => (hV l a b).2.2) hb
  have hvar := nonsynchronous_offset_energy_pos hn G h hns α j m u hθ μ
    (by linarith only [hμ]) hdegree
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  refine ⟨F,V,hF,hV,hs,hb,hdeg,hmean,henergy,?_⟩
  exact lt_of_lt_of_le (by positivity : (0 : ℝ)<(n : ℝ)*variance Finset.univ u/128) henergy

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.exists_nonzero_finite_parent_profile
