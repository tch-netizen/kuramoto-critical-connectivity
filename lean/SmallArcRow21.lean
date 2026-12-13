import SmallModel21
import SmallArcScalarGate

namespace KuramotoCore.Round12.SmallArc
open Scalar

set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option Elab.async false

theorem scalarRow21_00 : Row 6 models21 0 false := by decide +kernel

theorem scalarRow21_01 : Row 6 models21 0 true := by decide +kernel

theorem scalarRow21_10 : Row 6 models21 1 false := by decide +kernel

theorem scalarRow21_11 : Row 6 models21 1 true := by decide +kernel

theorem scalarRow21_20 : Row 6 models21 2 false := by decide +kernel

theorem scalarRow21_21 : Row 6 models21 2 true := by decide +kernel

theorem scalarRow21_30 : Row 6 models21 3 false := by decide +kernel

theorem scalarRow21_31 : Row 6 models21 3 true := by decide +kernel

theorem specialCases21 : SpecialCases 6 models21 := by
  intro k h
  fin_cases k
  · exact False.elim ((show siteId 6 0≠2 by decide) h)
  · exact False.elim ((show siteId 6 1≠2 by decide) h)
  · exact False.elim ((show siteId 6 2≠2 by decide) h)
  · exact False.elim ((show siteId 6 3≠2 by decide) h)

theorem cubic21 : Cubic (corners 6) (fun k=>(models21 k).rule) := by
  apply cubic_of_rows specialCases21
  intro i s
  fin_cases i <;> cases s
  · exact scalarRow21_00
  · exact scalarRow21_01
  · exact scalarRow21_10
  · exact scalarRow21_11
  · exact scalarRow21_20
  · exact scalarRow21_21
  · exact scalarRow21_30
  · exact scalarRow21_31

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.cubic21
