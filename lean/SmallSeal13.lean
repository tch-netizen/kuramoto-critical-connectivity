import SmallPermit13
import SmallArcRow13
import SmallSignFastAtlas13
import SmallJetFastBridge

namespace KuramotoCore.Round12.SmallArc

theorem excludes13 : Excludes (corners 5) :=
  Jet.Accelerated.exclusion prepared13 cubic13 SmallSign.Fast.atlas13

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.excludes13
