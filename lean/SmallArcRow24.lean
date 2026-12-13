import SmallModel24
import SmallArcScalarGate

namespace KuramotoCore.Round12.SmallArc
open Scalar

set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option Elab.async false

theorem scalarRow24_00 : Row 8 models24 0 false := by decide +kernel

theorem scalarRow24_01 : Row 8 models24 0 true := by decide +kernel

theorem scalarRow24_10 : Row 8 models24 1 false := by decide +kernel

theorem scalarRow24_11 : Row 8 models24 1 true := by decide +kernel

theorem scalarRow24_20 : Row 8 models24 2 false := by decide +kernel

theorem scalarRow24_21 : Row 8 models24 2 true := by decide +kernel

theorem scalarRow24_30 : Row 8 models24 3 false := by decide +kernel

theorem scalarRow24_31 : Row 8 models24 3 true := by decide +kernel

theorem specialCases24 : SpecialCases 8 models24 := by
  intro k h
  fin_cases k
  · exact False.elim ((show siteId 8 0≠2 by decide) h)
  · exact False.elim ((show siteId 8 1≠2 by decide) h)
  · refine ⟨?_,rfl,?_,?_,?_,?_⟩
    · rw [←starFrame_axes]
      exact ⟨rfl,rfl,rfl,rfl⟩
    all_goals intro s; cases s <;> rfl
  · exact False.elim ((show siteId 8 3≠2 by decide) h)

theorem cubic24 : Cubic (corners 8) (fun k=>(models24 k).rule) := by
  apply cubic_of_rows specialCases24
  intro i s
  fin_cases i <;> cases s
  · exact scalarRow24_00
  · exact scalarRow24_01
  · exact scalarRow24_10
  · exact scalarRow24_11
  · exact scalarRow24_20
  · exact scalarRow24_21
  · exact scalarRow24_30
  · exact scalarRow24_31

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.cubic24
