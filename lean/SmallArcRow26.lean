import SmallModel26
import SmallArcScalarGate

namespace KuramotoCore.Round12.SmallArc
open Scalar

set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option Elab.async false

theorem scalarRow26_00 : Row 10 models26 0 false := by decide +kernel

theorem scalarRow26_01 : Row 10 models26 0 true := by decide +kernel

theorem scalarRow26_10 : Row 10 models26 1 false := by decide +kernel

theorem scalarRow26_11 : Row 10 models26 1 true := by decide +kernel

theorem scalarRow26_20 : Row 10 models26 2 false := by decide +kernel

theorem scalarRow26_21 : Row 10 models26 2 true := by decide +kernel

theorem scalarRow26_30 : Row 10 models26 3 false := by decide +kernel

theorem scalarRow26_31 : Row 10 models26 3 true := by decide +kernel

theorem specialCases26 : SpecialCases 10 models26 := by
  intro k h
  fin_cases k
  · exact False.elim ((show siteId 10 0≠2 by decide) h)
  · exact False.elim ((show siteId 10 1≠2 by decide) h)
  · exact False.elim ((show siteId 10 2≠2 by decide) h)
  · exact False.elim ((show siteId 10 3≠2 by decide) h)

theorem cubic26 : Cubic (corners 10) (fun k=>(models26 k).rule) := by
  apply cubic_of_rows specialCases26
  intro i s
  fin_cases i <;> cases s
  · exact scalarRow26_00
  · exact scalarRow26_01
  · exact scalarRow26_10
  · exact scalarRow26_11
  · exact scalarRow26_20
  · exact scalarRow26_21
  · exact scalarRow26_30
  · exact scalarRow26_31

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.cubic26
