import SmallModel27
import SmallArcScalarGate

namespace KuramotoCore.Round12.SmallArc
open Scalar

set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option Elab.async false

theorem scalarRow27_00 : Row 11 models27 0 false := by decide +kernel

theorem scalarRow27_01 : Row 11 models27 0 true := by decide +kernel

theorem scalarRow27_10 : Row 11 models27 1 false := by decide +kernel

theorem scalarRow27_11 : Row 11 models27 1 true := by decide +kernel

theorem scalarRow27_20 : Row 11 models27 2 false := by decide +kernel

theorem scalarRow27_21 : Row 11 models27 2 true := by decide +kernel

theorem scalarRow27_30 : Row 11 models27 3 false := by decide +kernel

theorem scalarRow27_31 : Row 11 models27 3 true := by decide +kernel

theorem specialCases27 : SpecialCases 11 models27 := by
  intro k h
  fin_cases k
  · exact False.elim ((show siteId 11 0≠2 by decide) h)
  · exact False.elim ((show siteId 11 1≠2 by decide) h)
  · exact False.elim ((show siteId 11 2≠2 by decide) h)
  · exact False.elim ((show siteId 11 3≠2 by decide) h)

theorem cubic27 : Cubic (corners 11) (fun k=>(models27 k).rule) := by
  apply cubic_of_rows specialCases27
  intro i s
  fin_cases i <;> cases s
  · exact scalarRow27_00
  · exact scalarRow27_01
  · exact scalarRow27_10
  · exact scalarRow27_11
  · exact scalarRow27_20
  · exact scalarRow27_21
  · exact scalarRow27_30
  · exact scalarRow27_31

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.cubic27
