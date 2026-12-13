import SmallSeal00
import SmallSeal01
import SmallSeal10
import SmallSeal11
import SmallSeal12
import SmallSeal13
import SmallSeal21
import SmallSeal23
import SmallSeal24
import SmallSeal25
import SmallSeal26
import SmallSeal27

namespace KuramotoCore.Round12.SmallArc

theorem all_excluded : ∀i,Excludes (corners i) := by
  intro i
  fin_cases i
  · exact excludes00
  · exact excludes01
  · exact excludes10
  · exact excludes11
  · exact excludes12
  · exact excludes13
  · exact excludes21
  · exact excludes23
  · exact excludes24
  · exact excludes25
  · exact excludes26
  · exact excludes27

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.all_excluded
