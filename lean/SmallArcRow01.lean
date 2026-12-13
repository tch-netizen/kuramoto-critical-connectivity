import SmallModel01
import SmallArcScalarGate

namespace KuramotoCore.Round12.SmallArc
open Scalar

set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option Elab.async false

theorem scalarRow01_00 : Row 1 models01 0 false := by decide +kernel

theorem scalarRow01_01 : Row 1 models01 0 true := by decide +kernel

theorem scalarRow01_10 : Row 1 models01 1 false := by decide +kernel

theorem scalarRow01_11 : Row 1 models01 1 true := by decide +kernel

theorem scalarRow01_20 : Row 1 models01 2 false := by decide +kernel

theorem scalarRow01_21 : Row 1 models01 2 true := by decide +kernel

theorem scalarRow01_30 : Row 1 models01 3 false := by decide +kernel

theorem scalarRow01_31 : Row 1 models01 3 true := by decide +kernel

theorem specialCases01 : SpecialCases 1 models01 := by
  intro k h
  fin_cases k
  · exact False.elim ((show siteId 1 0≠2 by decide) h)
  · exact False.elim ((show siteId 1 1≠2 by decide) h)
  · refine ⟨?_,rfl,?_,?_,?_,?_⟩
    · rw [←starFrame_axes]
      exact ⟨rfl,rfl,rfl,rfl⟩
    all_goals intro s; cases s <;> rfl
  · exact False.elim ((show siteId 1 3≠2 by decide) h)

theorem cubic01 : Cubic (corners 1) (fun k=>(models01 k).rule) := by
  apply cubic_of_rows specialCases01
  intro i s
  fin_cases i <;> cases s
  · exact scalarRow01_00
  · exact scalarRow01_01
  · exact scalarRow01_10
  · exact scalarRow01_11
  · exact scalarRow01_20
  · exact scalarRow01_21
  · exact scalarRow01_30
  · exact scalarRow01_31

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.cubic01
