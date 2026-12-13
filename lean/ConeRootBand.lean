import ConeRootFrame
import ConeAxis6929Valid
import ConeUpper6929Valid
import ConeLower6929Valid
import ConeSum6929Valid
import HullEndpoint700
import RemainingBand

namespace KuramotoCore.Round12
open Cone Real

/-- Squared first resultant cap, independent of the gauge. -/
theorem orderNormSq_cap6929 {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (hd : (6929/10000:ℝ)*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (hl : IsLocalMinimum G θ) (hns : ¬Synchronous θ) :
    orderNormSq θ≤2353/1000000*(n:ℝ)^2 := by
  obtain ⟨φ,_,_,he,_,_,_,X,Y,_,hX,hY,_,hy,hyx,h₁,h₂,_⟩ :=
    Root.oriented6929 hn G hd hl hns ConeAxis6929.valid ConeUpper6929.valid
      ConeLower6929.valid ConeSum6929.valid
  exact Root.radius_of_oriented hn he hX hY hy hyx h₁ h₂

def NarrowWitness {n : ℕ} (G : Graph n) (θ : Phase n) : Prop :=
  BandWitness G θ ∧ (minimumDegree G:ℝ)+1<700/1000*(n:ℝ) ∧
  9/10*(n:ℝ)<sqrt (orderNormSq (fun i=>4*θ i)) ∧
  orderNormSq θ≤2353/1000000*(n:ℝ)^2

theorem narrowWitness_of_closed_degree {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (hd : S7Explicit.mu0*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (hl : IsLocalMinimum G θ) (hns : ¬Synchronous θ) : NarrowWitness G θ := by
  have hd' : (6929/10000:ℝ)*(n:ℝ)≤(minimumDegree G:ℝ)+1 :=
    (mul_le_mul_of_nonneg_right (by linarith only [S7Explicit.mu0_bounds.1] :
       (6929/10000:ℝ)≤S7Explicit.mu0) (Nat.cast_nonneg n)).trans hd
  exact ⟨bandWitness_of_closed_degree hn G hd hl hns,
    lt_of_not_ge (fun hu => hns (Arc.sync_closed_700 hn G hu hl)),
    Quartic.closed_fourth_lower90 hn G hl hns hd',orderNormSq_cap6929 hn G hd' hl hns⟩

theorem critical_eq_mu0_iff_narrow_empty :
    criticalConnectivity=S7Explicit.mu0 ↔
      ∀n : ℕ, 2≤n → ∀G : Graph n, ∀θ : Phase n, ¬ NarrowWitness G θ := by
  rw [critical_eq_mu0_iff_band_empty]
  constructor
  · exact fun H n hn G θ hw => H n hn G θ hw.1
  · exact fun H n hn G θ hw => H n hn G θ
      (narrowWitness_of_closed_degree (by omega) G hw.1.le hw.2.1 hw.2.2.1)

end KuramotoCore.Round12

#print axioms KuramotoCore.Round12.orderNormSq_cap6929
#print axioms KuramotoCore.Round12.narrowWitness_of_closed_degree
#print axioms KuramotoCore.Round12.critical_eq_mu0_iff_narrow_empty
