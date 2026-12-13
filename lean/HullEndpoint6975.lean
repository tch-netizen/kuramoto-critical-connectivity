import ThresholdAttainment
import Hull6975Orientation
import Hull6975Rows
import Hull6975AllSigns
import Hull6975Gram
import ConeMovingProjection
import ConeAxis6929Valid
import ConeUpper6929Valid
import ConeLower6929Valid
import ConeSum6929Valid
import ConeAxis6975Valid
import ConeUpper6975Valid
import ConeLower6975Valid
import ConeSum6975Valid

noncomputable section
namespace KuramotoCore.Round12.Arc
open Hull
variable {n : ℕ}

theorem validA6975 : priceA6975.data.Valid :=
  price_valid priceA6975 (by decide +kernel) fA6975_psd MA6975_psd nonnegA6975 allA6975P allA6975G

theorem validB6975 : priceB6975.data.Valid :=
  price_valid priceB6975 (by decide +kernel) fB6975_psd MB6975_psd nonnegB6975 allB6975P allB6975G

theorem sync_closed_6975 (hn : 0<n) (G : Graph n)
    (hd : (6975/10000:ℝ)*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    {θ : Phase n} (h : IsLocalMinimum G θ) : Synchronous θ :=
  sync_closed_6975_of_projected hn G hd h priceA6975.data priceB6975.data validA6975 validB6975
    rows6975 (Cone.Moving.projections6975 hn G hd
      Cone.ConeAxis6929.valid Cone.ConeUpper6929.valid Cone.ConeLower6929.valid Cone.ConeSum6929.valid
      Cone.ConeAxis6975.valid Cone.ConeUpper6975.valid
      Cone.ConeLower6975.valid Cone.ConeSum6975.valid)

theorem universalSynchronization_6975 : UniversalSynchronization (6975/10000:ℝ) := by
  intro n hn G hG θ h
  have hp : (0:ℝ)<((n-1:ℕ):ℝ) := by exact_mod_cast (show 0<n-1 by omega)
  have hd := (le_div_iff₀ hp).mp hG
  rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at hd
  exact sync_closed_6975 (by omega) G (by linarith only [hd]) h

theorem criticalConnectivity_le_6975 : criticalConnectivity≤(6975/10000:ℝ) :=
  (universalSynchronization_iff_critical_le _).mp universalSynchronization_6975

end KuramotoCore.Round12.Arc
end

#print axioms KuramotoCore.Round12.Arc.sync_closed_6975
#print axioms KuramotoCore.Round12.Arc.criticalConnectivity_le_6975
