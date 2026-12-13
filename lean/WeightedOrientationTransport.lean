import WeightedOrientationTransportMoments
import WeightedOrientationTransportField
import UpperOrderBounds
import PrincipalHarmonicDirection

open scoped BigOperators

namespace KuramotoCore.Round12.Transport

theorem first_aligned {n : ℕ} (θ : Phase n) :
    ∃ φ : ℝ, cosOrder (fun i => θ i-φ) = Real.sqrt (orderNormSq θ) ∧
      sinOrder (fun i => θ i-φ) = 0 := by
  obtain ⟨φ,hc,hs⟩ := PrincipalHarmonic.exists_second_aligned (fun i => θ i/2)
  refine ⟨2*φ,?_⟩
  have h : (fun i => 2*(θ i/2-φ)) = (fun i => θ i-2*φ) := by funext i; ring
  have ht : (fun i => 2*(θ i/2)) = θ := by funext i; ring
  rw [h,secondNorm,ht] at hc
  rw [h] at hs
  exact ⟨hc,hs⟩

/-- One normalized harmonic test gives a quadratic inequality without requiring
nonsynchrony or a density threshold. -/
theorem localMinimum_first_inequality {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ) (d : ℝ)
    (hd : ∀ i,d ≤ (G.degree i:ℝ)+1) :
    d*((n:ℝ)-46677/100000*Real.sqrt (orderNormSq θ)) ≤
      75040/100000*(n:ℝ)^2 - 91210/100000*(n:ℝ)*Real.sqrt (orderNormSq θ) +
        74742/100000*Real.sqrt (orderNormSq θ)^2 := by
  obtain ⟨φ,hc,hs⟩ := first_aligned θ
  have ht := (physical_test G h d hd φ).trans (sum_Q_le (fun i => θ i-φ))
  rw [orderNormSq,hc,hs] at ht
  simpa only [zero_pow (by norm_num : (2:ℕ)≠0),add_zero] using ht

/-- A global first-harmonic cap for any nonsynchronous physical local minimum.
The minimum degree counts the diagonal in this normalization. -/
theorem localMinimum_first_cap {n : ℕ} (hn : 0 < n) (G : Graph n)
    (hdeg : (6929/10000:ℝ)*(n:ℝ) ≤ (minimumDegree G:ℝ)+1)
    {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ) :
    Real.sqrt (orderNormSq θ) < (23/200:ℝ)*(n:ℝ) := by
  classical
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsmall := (localMinimum_closed_degree_order_bounds hn G (6929/10000)
    (by norm_num) (by norm_num) hdeg h hns).1
  have hc : Real.sqrt (orderNormSq θ) ≤ 1/2*(n:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith only [hsmall,sq_nonneg (n:ℝ)]⟩
  have hd (i : Fin n) : (6929/10000:ℝ)*(n:ℝ) ≤ (G.degree i:ℝ)+1 := by
    have hi : minimumDegree G ≤ G.degree i := G.minDegree_le_degree i
    have hu : (minimumDegree G:ℝ) ≤ (G.degree i:ℝ) := by exact_mod_cast hi
    exact hdeg.trans (add_le_add_right hu _)
  exact lt_of_not_ge fun hl =>
    not_le_of_gt (gap _ _ hnR hl hc) (localMinimum_first_inequality G h _ hd)

theorem first_cap_of_connectivity {n : ℕ} (hn : 2 ≤ n) (G : Graph n)
    (hG : (6929/10000:ℝ) ≤ connectivity G)
    {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ) :
    Real.sqrt (orderNormSq θ) < (23/200:ℝ)*(n:ℝ) := by
  have hden : (0:ℝ) < ((n-1:ℕ):ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have hm := (le_div_iff₀ hden).mp hG
  simp only [connectivity,Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at hm
  exact localMinimum_first_cap (by omega) G (by linarith only [hm]) h hns

end KuramotoCore.Round12.Transport

#print axioms KuramotoCore.Round12.Transport.first_aligned
#print axioms KuramotoCore.Round12.Transport.localMinimum_first_inequality
#print axioms KuramotoCore.Round12.Transport.localMinimum_first_cap
#print axioms KuramotoCore.Round12.Transport.first_cap_of_connectivity
