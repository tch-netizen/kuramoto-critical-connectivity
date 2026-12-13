import SmallPermit01
import SmallArcRow01
import SmallSignFastAtlas01
import SmallJetFastBridge

namespace KuramotoCore.Round12.SmallArc

theorem excludes01 : Excludes (corners 1) :=
  Jet.Accelerated.exclusion prepared01 cubic01 SmallSign.Fast.atlas01

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.excludes01
