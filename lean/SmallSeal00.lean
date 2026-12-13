import SmallPermit00
import SmallArcRow00
import SmallSignFastAtlas00
import SmallJetFastBridge

namespace KuramotoCore.Round12.SmallArc

theorem excludes00 : Excludes (corners 0) :=
  Jet.Accelerated.exclusion prepared00 cubic00 SmallSign.Fast.atlas00

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.excludes00
