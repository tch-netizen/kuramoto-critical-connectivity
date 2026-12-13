import SmallModel13
import SmallArcScalarGate

namespace KuramotoCore.Round12.SmallArc
open Scalar

set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option Elab.async false

theorem scalarRow13_00 : Row 5 models13 0 false := by decide +kernel

theorem scalarRow13_01 : Row 5 models13 0 true := by decide +kernel

theorem scalarRow13_10 : Row 5 models13 1 false := by decide +kernel

theorem scalarRow13_11 : Row 5 models13 1 true := by decide +kernel

theorem scalarRow13_20 : Row 5 models13 2 false := by decide +kernel

theorem scalarRow13_21 : Row 5 models13 2 true := by decide +kernel

theorem scalarRow13_30 : Row 5 models13 3 false := by decide +kernel

theorem scalarRow13_31 : Row 5 models13 3 true := by decide +kernel

theorem specialCases13 : SpecialCases 5 models13 := by
  intro k h
  fin_cases k
  · exact False.elim ((show siteId 5 0≠2 by decide) h)
  · exact False.elim ((show siteId 5 1≠2 by decide) h)
  · exact False.elim ((show siteId 5 2≠2 by decide) h)
  · exact False.elim ((show siteId 5 3≠2 by decide) h)

theorem cubic13 : Cubic (corners 5) (fun k=>(models13 k).rule) := by
  apply cubic_of_rows specialCases13
  intro i s
  fin_cases i <;> cases s
  · exact scalarRow13_00
  · exact scalarRow13_01
  · exact scalarRow13_10
  · exact scalarRow13_11
  · exact scalarRow13_20
  · exact scalarRow13_21
  · exact scalarRow13_30
  · exact scalarRow13_31

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.cubic13
