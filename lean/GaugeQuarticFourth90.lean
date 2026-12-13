import GaugeQuarticHighExcluded
import GaugeQuarticEastExcluded
import GaugeQuarticWestExcluded
import GaugeQuarticBridgeExcluded
import GaugeQuarticNinety
import QuarticFourth60

namespace KuramotoCore.Round12.Quartic

/-- At the closed degree floor 6929/10000, a nonsynchronous minimum
has fourth order amplitude greater than nine tenths. -/
theorem closed_fourth_lower90 {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (hd : (6929/10000:ℝ)*(n:ℝ)≤(minimumDegree G:ℝ)+1) :
    (9/10:ℝ)*(n:ℝ)<Real.sqrt (orderNormSq (fun x=>4*θ x)) :=
  Gauge.cover_ninety Gauge.West.excluded Gauge.East.excluded Gauge.Bridge.excluded
    Gauge.High.excluded hn G h hns hd (closed_fourth_lower hn G h hns hd).le

theorem connectivity_fourth_lower90 {n : ℕ} (hn : 2≤n) (G : Graph n)
    (hG : (6929/10000:ℝ)≤connectivity G) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ) :
    (9/10:ℝ)*(n:ℝ)<Real.sqrt (orderNormSq (fun x=>4*θ x)) := by
  have hden : (0:ℝ)<((n-1:ℕ):ℝ) := by exact_mod_cast (show 0<n-1 by omega)
  have hm := (le_div_iff₀ hden).mp hG
  simp only [connectivity,Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at hm
  exact closed_fourth_lower90 (by omega) G h hns (by linarith only [hm])

end KuramotoCore.Round12.Quartic

#print axioms KuramotoCore.Round12.Quartic.closed_fourth_lower90
#print axioms KuramotoCore.Round12.Quartic.connectivity_fourth_lower90
