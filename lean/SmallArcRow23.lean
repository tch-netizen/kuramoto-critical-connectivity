import SmallModel23
import SmallArcScalarGate

namespace KuramotoCore.Round12.SmallArc
open Scalar

set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option Elab.async false

theorem scalarRow23_00 : Row 7 models23 0 false := by decide +kernel

theorem scalarRow23_01 : Row 7 models23 0 true := by decide +kernel

theorem scalarRow23_10 : Row 7 models23 1 false := by decide +kernel

theorem scalarRow23_11 : Row 7 models23 1 true := by decide +kernel

theorem scalarRow23_20 : Row 7 models23 2 false := by decide +kernel

theorem scalarRow23_21 : Row 7 models23 2 true := by decide +kernel

theorem scalarRow23_30 : Row 7 models23 3 false := by decide +kernel

theorem scalarRow23_31 : Row 7 models23 3 true := by decide +kernel

theorem specialCases23 : SpecialCases 7 models23 := by
  intro k h
  fin_cases k
  · exact False.elim ((show siteId 7 0≠2 by decide) h)
  · exact False.elim ((show siteId 7 1≠2 by decide) h)
  · exact False.elim ((show siteId 7 2≠2 by decide) h)
  · exact False.elim ((show siteId 7 3≠2 by decide) h)

theorem cubic23 : Cubic (corners 7) (fun k=>(models23 k).rule) := by
  apply cubic_of_rows specialCases23
  intro i s
  fin_cases i <;> cases s
  · exact scalarRow23_00
  · exact scalarRow23_01
  · exact scalarRow23_10
  · exact scalarRow23_11
  · exact scalarRow23_20
  · exact scalarRow23_21
  · exact scalarRow23_30
  · exact scalarRow23_31

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.cubic23
