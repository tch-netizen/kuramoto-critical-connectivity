import EndpointSum
import DenseConnectivity
import QuarterSupport
import WeightedOrientationTransport
import QuadrupoleCap

open scoped BigOperators
noncomputable section
namespace KuramotoCore.Round12.Endpoint
open FarGlobal
variable {n : ℕ}

theorem all_degrees (G : Graph n) [DecidableRel G.Adj] {d : ℝ}
    (hd : d≤(minimumDegree G:ℝ)+1) (i : Fin n) : d≤(G.degree i:ℝ)+1 := by
  have he : minimumDegree G = G.minDegree := by
    unfold minimumDegree
    congr 1
  have h : minimumDegree G ≤ G.degree i := he.trans_le (G.minDegree_le_degree i)
  exact hd.trans (add_le_add_right (by exact_mod_cast h) _)

/-- Universal physical degree bound. The positive fourth deficit cancels,
    leaving a linear bound in the three normalized harmonic amplitudes. -/
theorem localMinimum_linear (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (hhalf : (n:ℝ)<2*((minimumDegree G:ℝ)+1)) :
    (minimumDegree G:ℝ)+1 ≤ rate θ + 1909/100000*
      ((n:ℝ)-Real.sqrt (orderNormSq (fun i=>4*θ i))) := by
  classical
  have hp : G.Preconnected := by
    apply preconnected_of_minDegree G
    change n < 2*(minimumDegree G+1)
    exact_mod_cast hhalf
  obtain ⟨α,R,hg⟩ := exists_gauge hn θ
  have hpos : 0<1-R := by
    apply sub_pos.mpr
    refine hg.hi.lt_of_ne ?_
    intro he
    apply hns
    apply QuarterSupport.synchronous_of_fourfold_synchronous G hp h
    apply (orderNormSq_eq_card_sq_iff _).mp
    simpa only [he,one_pow,mul_one] using hg.norm
  have hR : Real.sqrt (orderNormSq (fun i=>4*θ i))=(n:ℝ)*R := by
    rw [hg.norm,← mul_pow,Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hg.lo)]
  have hb := (p.physical_clip valid G h α ((minimumDegree G:ℝ)+1)
    (all_degrees G le_rfl)).trans (clip_total hg)
  rw [p.weight_sum hg,show p.a₀=0 from rfl,show p.a₁=1 from rfl] at hb
  rw [hR]
  apply le_of_mul_le_mul_left _ (mul_pos (by exact_mod_cast hn : (0:ℝ)<n) hpos)
  linarith only [hb]

theorem harmonic_bounds (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (μ : ℝ) (hμ : 6929/10000≤μ) (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1) :
    Real.sqrt (orderNormSq θ)<(23/200:ℝ)*(n:ℝ) ∧
    μ*(n:ℝ)*((n:ℝ)-46677/100000*Real.sqrt (orderNormSq θ)) ≤
      75040/100000*(n:ℝ)^2 - 91210/100000*(n:ℝ)*Real.sqrt (orderNormSq θ) +
        74742/100000*Real.sqrt (orderNormSq θ)^2 ∧
    secondNorm θ ≤ (3-4*μ)*(n:ℝ) ∧
    μ*(n:ℝ) ≤ rate θ + 1909/100000*((n:ℝ)-Real.sqrt (orderNormSq (fun i=>4*θ i))) := by
  classical
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hlow := (mul_le_mul_of_nonneg_right hμ hn'.le).trans hd
  exact ⟨Transport.localMinimum_first_cap hn G hlow h hns,
    Transport.localMinimum_first_inequality G h _ (all_degrees G hd),
    Quadrupole.localMinimum_second_cap hn G h hns μ (by linarith only [hμ]) hd,
    hd.trans (localMinimum_linear hn G h hns (by linarith only [hlow,hn']))⟩

end KuramotoCore.Round12.Endpoint
end

#print axioms KuramotoCore.Round12.Endpoint.localMinimum_linear
#print axioms KuramotoCore.Round12.Endpoint.harmonic_bounds
