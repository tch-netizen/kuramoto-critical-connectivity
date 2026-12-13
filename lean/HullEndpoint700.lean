import ThresholdAttainment
import Hull700Orientation
import Hull700Rows
import Hull700AllSigns
import Hull700Gram
import ConeOrientation
import ConeAxis700Valid
import ConeUpper700Valid
import ConeLower700Valid
import ConeSum700Valid

noncomputable section
namespace KuramotoCore.Round12.Arc
open Hull
variable {n : ℕ}

theorem validA700 : priceA700.data.Valid :=
  price_valid priceA700 (by decide +kernel) fA700_psd MA700_psd nonnegA700 allA700P allA700G

theorem validB700 : priceB700.data.Valid :=
  price_valid priceB700 (by decide +kernel) fB700_psd MB700_psd nonnegB700 allB700P allB700G

theorem sync_closed_700 (hn : 0<n) (G : Graph n)
    (hd : (700/1000:ℝ)*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    {θ : Phase n} (h : IsLocalMinimum G θ) : Synchronous θ :=
  sync_closed_700_of_projected hn G hd h priceA700.data priceB700.data validA700 validB700
    rows700 (Cone.projections700 hn G hd Cone.ConeAxis700.valid Cone.ConeUpper700.valid
      Cone.ConeLower700.valid Cone.ConeSum700.valid)

theorem universalSynchronization_700 : UniversalSynchronization (700/1000:ℝ) := by
  intro n hn G hG θ h
  have hp : (0:ℝ)<((n-1:ℕ):ℝ) := by exact_mod_cast (show 0<n-1 by omega)
  have hd := (le_div_iff₀ hp).mp hG
  rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at hd
  exact sync_closed_700 (by omega) G (by linarith only [hd]) h

theorem criticalConnectivity_le_700 : criticalConnectivity≤(700/1000:ℝ) :=
  (universalSynchronization_iff_critical_le _).mp universalSynchronization_700

end KuramotoCore.Round12.Arc
end

#print axioms KuramotoCore.Round12.Arc.sync_closed_700
#print axioms KuramotoCore.Round12.Arc.criticalConnectivity_le_700
