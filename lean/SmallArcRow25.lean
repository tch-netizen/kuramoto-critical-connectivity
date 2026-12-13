import SmallModel25
import SmallArcScalarGate

namespace KuramotoCore.Round12.SmallArc
open Scalar

set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option Elab.async false

theorem scalarRow25_00 : Row 9 models25 0 false := by decide +kernel

theorem scalarRow25_01 : Row 9 models25 0 true := by decide +kernel

theorem scalarRow25_10 : Row 9 models25 1 false := by decide +kernel

theorem scalarRow25_11 : Row 9 models25 1 true := by decide +kernel

theorem scalarRow25_20 : Row 9 models25 2 false := by decide +kernel

theorem scalarRow25_21 : Row 9 models25 2 true := by decide +kernel

theorem scalarRow25_30 : Row 9 models25 3 false := by decide +kernel

theorem scalarRow25_31 : Row 9 models25 3 true := by decide +kernel

theorem specialCases25 : SpecialCases 9 models25 := by
  intro k h
  fin_cases k
  · exact False.elim ((show siteId 9 0≠2 by decide) h)
  · exact False.elim ((show siteId 9 1≠2 by decide) h)
  · refine ⟨?_,rfl,?_,?_,?_,?_⟩
    · rw [←starFrame_axes]
      exact ⟨rfl,rfl,rfl,rfl⟩
    all_goals intro s; cases s <;> rfl
  · exact False.elim ((show siteId 9 3≠2 by decide) h)

theorem cubic25 : Cubic (corners 9) (fun k=>(models25 k).rule) := by
  apply cubic_of_rows specialCases25
  intro i s
  fin_cases i <;> cases s
  · exact scalarRow25_00
  · exact scalarRow25_01
  · exact scalarRow25_10
  · exact scalarRow25_11
  · exact scalarRow25_20
  · exact scalarRow25_21
  · exact scalarRow25_30
  · exact scalarRow25_31

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.cubic25
