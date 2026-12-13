import SmallModel10
import SmallArcScalarGate

namespace KuramotoCore.Round12.SmallArc
open Scalar

set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option Elab.async false

theorem scalarRow10_00 : Row 2 models10 0 false := by decide +kernel

theorem scalarRow10_01 : Row 2 models10 0 true := by decide +kernel

theorem scalarRow10_10 : Row 2 models10 1 false := by decide +kernel

theorem scalarRow10_11 : Row 2 models10 1 true := by decide +kernel

theorem scalarRow10_20 : Row 2 models10 2 false := by decide +kernel

theorem scalarRow10_21 : Row 2 models10 2 true := by decide +kernel

theorem scalarRow10_30 : Row 2 models10 3 false := by decide +kernel

theorem scalarRow10_31 : Row 2 models10 3 true := by decide +kernel

theorem specialCases10 : SpecialCases 2 models10 := by
  intro k h
  fin_cases k
  · exact False.elim ((show siteId 2 0≠2 by decide) h)
  · exact False.elim ((show siteId 2 1≠2 by decide) h)
  · refine ⟨?_,rfl,?_,?_,?_,?_⟩
    · rw [←starFrame_axes]
      exact ⟨rfl,rfl,rfl,rfl⟩
    all_goals intro s; cases s <;> rfl
  · exact False.elim ((show siteId 2 3≠2 by decide) h)

theorem cubic10 : Cubic (corners 2) (fun k=>(models10 k).rule) := by
  apply cubic_of_rows specialCases10
  intro i s
  fin_cases i <;> cases s
  · exact scalarRow10_00
  · exact scalarRow10_01
  · exact scalarRow10_10
  · exact scalarRow10_11
  · exact scalarRow10_20
  · exact scalarRow10_21
  · exact scalarRow10_30
  · exact scalarRow10_31

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.cubic10
