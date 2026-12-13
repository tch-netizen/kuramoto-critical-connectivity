import CurrentBoxes
import CurrentHard

namespace KuramotoCore.Round12.Current

set_option maxHeartbeats 80000000
set_option maxRecDepth 8000

theorem hard_degree : ∀k x,Sector k x → 0≤hard.w k x := by
  apply degree_nonneg
  intro k s
  fin_cases k <;> cases s <;> decide +kernel

theorem hard750 : Covers hard 750 2340 1400 := by
  intro k s
  fin_cases k <;> cases s <;> decide +kernel

theorem hard550 : Covers hard 550 2340 970 := by
  intro k s
  fin_cases k <;> cases s <;> decide +kernel

theorem hard2520 : Covers hard 2520 2800 2250 := by
  intro k s
  fin_cases k <;> cases s <;> decide +kernel

theorem hard1200 : Covers hard 1200 2800 1400 := by
  intro k s
  fin_cases k <;> cases s <;> decide +kernel

theorem hard900 : Covers hard 900 2800 1220 := by
  intro k s
  fin_cases k <;> cases s <;> decide +kernel

end KuramotoCore.Round12.Current
#print axioms KuramotoCore.Round12.Current.hard_degree
#print axioms KuramotoCore.Round12.Current.hard550
