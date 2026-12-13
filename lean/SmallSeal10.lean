import SmallPermit10
import SmallArcRow10
import SmallSignFastAtlas10
import SmallJetFastBridge

namespace KuramotoCore.Round12.SmallArc

theorem excludes10 : Excludes (corners 2) :=
  Jet.Accelerated.exclusion prepared10 cubic10 SmallSign.Fast.atlas10

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.excludes10
