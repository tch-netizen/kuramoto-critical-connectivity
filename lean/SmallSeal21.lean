import SmallPermit21
import SmallArcRow21
import SmallSignFastAtlas21
import SmallJetFastBridge

namespace KuramotoCore.Round12.SmallArc

theorem excludes21 : Excludes (corners 6) :=
  Jet.Accelerated.exclusion prepared21 cubic21 SmallSign.Fast.atlas21

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.excludes21
