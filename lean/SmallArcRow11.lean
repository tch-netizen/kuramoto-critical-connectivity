import SmallModel11
import SmallArcScalarGate

namespace KuramotoCore.Round12.SmallArc
open Scalar

set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option Elab.async false

theorem scalarRow11_00 : Row 3 models11 0 false := by decide +kernel

theorem scalarRow11_01 : Row 3 models11 0 true := by decide +kernel

theorem scalarRow11_10 : Row 3 models11 1 false := by decide +kernel

theorem scalarRow11_11 : Row 3 models11 1 true := by decide +kernel

theorem scalarRow11_20 : Row 3 models11 2 false := by decide +kernel

theorem scalarRow11_21 : Row 3 models11 2 true := by decide +kernel

theorem scalarRow11_30 : Row 3 models11 3 false := by decide +kernel

theorem scalarRow11_31 : Row 3 models11 3 true := by decide +kernel

theorem specialCases11 : SpecialCases 3 models11 := by
  intro k h
  fin_cases k
  · exact False.elim ((show siteId 3 0≠2 by decide) h)
  · exact False.elim ((show siteId 3 1≠2 by decide) h)
  · exact False.elim ((show siteId 3 2≠2 by decide) h)
  · exact False.elim ((show siteId 3 3≠2 by decide) h)

theorem cubic11 : Cubic (corners 3) (fun k=>(models11 k).rule) := by
  apply cubic_of_rows specialCases11
  intro i s
  fin_cases i <;> cases s
  · exact scalarRow11_00
  · exact scalarRow11_01
  · exact scalarRow11_10
  · exact scalarRow11_11
  · exact scalarRow11_20
  · exact scalarRow11_21
  · exact scalarRow11_30
  · exact scalarRow11_31

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.cubic11
