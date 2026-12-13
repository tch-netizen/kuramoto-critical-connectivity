import SmallPermit26
import SmallArcRow26
import SmallSignFastAtlas26
import SmallJetFastBridge

namespace KuramotoCore.Round12.SmallArc

theorem excludes26 : Excludes (corners 10) :=
  Jet.Accelerated.exclusion prepared26 cubic26 SmallSign.Fast.atlas26

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.excludes26
