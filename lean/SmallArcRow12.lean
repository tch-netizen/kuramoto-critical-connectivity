import SmallModel12
import SmallArcScalarGate

namespace KuramotoCore.Round12.SmallArc
open Scalar

set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option Elab.async false

theorem scalarRow12_00 : Row 4 models12 0 false := by decide +kernel

theorem scalarRow12_01 : Row 4 models12 0 true := by decide +kernel

theorem scalarRow12_10 : Row 4 models12 1 false := by decide +kernel

theorem scalarRow12_11 : Row 4 models12 1 true := by decide +kernel

theorem scalarRow12_20 : Row 4 models12 2 false := by decide +kernel

theorem scalarRow12_21 : Row 4 models12 2 true := by decide +kernel

theorem scalarRow12_30 : Row 4 models12 3 false := by decide +kernel

theorem scalarRow12_31 : Row 4 models12 3 true := by decide +kernel

theorem specialCases12 : SpecialCases 4 models12 := by
  intro k h
  fin_cases k
  · exact False.elim ((show siteId 4 0≠2 by decide) h)
  · exact False.elim ((show siteId 4 1≠2 by decide) h)
  · refine ⟨?_,rfl,?_,?_,?_,?_⟩
    · rw [←starFrame_axes]
      exact ⟨rfl,rfl,rfl,rfl⟩
    all_goals intro s; cases s <;> rfl
  · exact False.elim ((show siteId 4 3≠2 by decide) h)

theorem cubic12 : Cubic (corners 4) (fun k=>(models12 k).rule) := by
  apply cubic_of_rows specialCases12
  intro i s
  fin_cases i <;> cases s
  · exact scalarRow12_00
  · exact scalarRow12_01
  · exact scalarRow12_10
  · exact scalarRow12_11
  · exact scalarRow12_20
  · exact scalarRow12_21
  · exact scalarRow12_30
  · exact scalarRow12_31

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.cubic12
