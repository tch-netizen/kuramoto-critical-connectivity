import WeakMassSupport
import QuarterNormalizedGeometry

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray
open TinyTrial QuarterRepair

/-- Actual closed degrees and weak quarter concentration give a balanced
fractional four-block parent. Distant phases are arbitrary. -/
theorem weak_mass_repair {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (B : Finset (Fin n)) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ))
    (μ ε : ℝ) (hμ : 6929/10000≤μ) (hε : 0<ε) (hsmall : ε≤1/1000000000)
    (hu : ∀ i∈B,|u i|≤ε/4) (hb : ((outside B).card:ℝ)≤ε^2*(n:ℝ)/100)
    (hdegree : ∀ i,μ*(n : ℝ)≤(G.degree i : ℝ)+1) :
    let C := weakRetained G B j ε
    ((outside C).card:ℝ)≤3*ε*(n:ℝ) ∧
    (∀ l,(n:ℝ)/16≤((group C j l).card:ℝ)) ∧
    ∃ (F : ℝ) (V : (l : Fin 4) → retainedQuarterVertices C j l → retainedQuarterVertices C j (l+1) → ℝ),
      (n : ℝ)^2/1024≤F ∧
      (∀ l a b,0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
        (1-48000*ε)*edge G a.val b.val≤V l a b) ∧
      (∀ l,(∑ a,repairedDegree C j V l a)=F) ∧
      (∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c) ∧
      (∀ l a,(n : ℝ)/64≤repairedDegree C j V l a ∧ repairedDegree C j V l a≤n) ∧
      (∀ l a,(μ-48004*ε)*(C.card : ℝ)-((group C j l).card : ℝ)≤2*repairedDegree C j V l a) := by
  let C := weakRetained G B j ε
  have hbad := weakRetained_card hn G h B α j m u hθ ε hε (by linarith only [hsmall]) hu hb
  have huc : ∀ i∈C,|u i|≤ε := fun i hi =>
    (hu i (weakRetained_subset G B j ε hi)).trans (by linarith only [hε])
  have hop := weakRetained_row G B j ε
  have hbal := weak_balance G h C α j m u hθ ε hε huc hbad
  have hrep := weak_support hn G h hns C α j m u hθ μ ε hμ (by linarith only [hsmall]) huc
    hdegree hop hbad hbal
  have hsize (l : Fin 4) : (n : ℝ)/16≤((group C j l).card : ℝ) := by
    have hh := nearQuarter_retained_group_lower G C j μ ε hdegree hrep hop hbad l
    have hscalar : 33/16+6*ε≤3*μ := by linarith only [hμ,hsmall]
    have hm := mul_le_mul_of_nonneg_right hscalar (Nat.cast_nonneg n : (0 : ℝ)≤_)
    nlinarith only [hh,hm]
  have hdensity : ∀ a∈C,(5/8 : ℝ)*((group C j (j a+1)).card : ℝ)≤mainWeight G C j a (j a+1) := by
    intro a ha
    exact (nearQuarter_adjacent_density G C j μ ε (by linarith only [hμ,hsmall])
      hdegree hrep hop hbad hbal a ha).1
  obtain ⟨F0,t,V,ht,hV,hr,hc⟩ := retained_quarter_repair hn G C j μ ε hε.le
    (by linarith only [hsmall]) (by linarith only [hμ,hsmall]) (by linarith only [hμ,hsmall])
    hdegree hrep hop hbad hbal
  let F := (1-24000*ε)*F0
  have hs : ∀ l,(∑ a,repairedDegree C j V l a)=F := by
    intro l
    change (∑ a,∑ b,V l a b)=F
    simp_rw [hr]
    rw [← Finset.mul_sum,ht l]
  have hbalance : ∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c := by
    intro l b
    rw [hc l b,hr (l+1) b]
  have hdeg := repaired_degree_bounds G C j ε (by linarith only [hsmall]) hsize hdensity V
    (fun l a b => (hV l a b).2.1) (fun l a b => (hV l a b).2.2)
  have hF := repaired_common_mass_lower C j V F hs hsize (fun l a => (hdeg l a).1)
  have hfloor := repaired_degree_floor G C j μ ε hε.le hdegree hop hbad V
    (fun l a b => (hV l a b).2.2) hbalance
  have hfloor' := repaired_floor_change_normalization C j V (μ-48004*ε)
    (by linarith only [hμ,hsmall]) hfloor
  exact ⟨hbad,hsize,F,V,hF,hV,hs,hbalance,hdeg,hfloor'⟩

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.weak_mass_repair
