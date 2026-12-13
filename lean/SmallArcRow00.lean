import SmallModel00
import SmallArcScalarGate

namespace KuramotoCore.Round12.SmallArc
open Scalar

set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option Elab.async false

theorem scalarRow00_00 : Row 0 models00 0 false := by decide +kernel

theorem scalarRow00_01 : Row 0 models00 0 true := by decide +kernel

theorem scalarRow00_10 : Row 0 models00 1 false := by decide +kernel

theorem scalarRow00_11 : Row 0 models00 1 true := by decide +kernel

theorem scalarRow00_20 : Row 0 models00 2 false := by decide +kernel

theorem scalarRow00_21 : Row 0 models00 2 true := by decide +kernel

theorem scalarRow00_30 : Row 0 models00 3 false := by decide +kernel

theorem scalarRow00_31 : Row 0 models00 3 true := by decide +kernel

theorem specialCases00 : SpecialCases 0 models00 := by
  intro k h
  fin_cases k
  · exact False.elim ((show siteId 0 0≠2 by decide) h)
  · exact False.elim ((show siteId 0 1≠2 by decide) h)
  · refine ⟨?_,rfl,?_,?_,?_,?_⟩
    · rw [←starFrame_axes]
      exact ⟨rfl,rfl,rfl,rfl⟩
    all_goals intro s; cases s <;> rfl
  · exact False.elim ((show siteId 0 3≠2 by decide) h)

theorem cubic00 : Cubic (corners 0) (fun k=>(models00 k).rule) := by
  apply cubic_of_rows specialCases00
  intro i s
  fin_cases i <;> cases s
  · exact scalarRow00_00
  · exact scalarRow00_01
  · exact scalarRow00_10
  · exact scalarRow00_11
  · exact scalarRow00_20
  · exact scalarRow00_21
  · exact scalarRow00_30
  · exact scalarRow00_31

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.cubic00
