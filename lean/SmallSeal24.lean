import SmallPermit24
import SmallArcRow24
import SmallSignFastAtlas24
import SmallJetFastBridge

namespace KuramotoCore.Round12.SmallArc

theorem excludes24 : Excludes (corners 8) :=
  Jet.Accelerated.exclusion prepared24 cubic24 SmallSign.Fast.atlas24

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.excludes24
