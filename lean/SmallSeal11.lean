import SmallPermit11
import SmallArcRow11
import SmallSignFastAtlas11
import SmallJetFastBridge

namespace KuramotoCore.Round12.SmallArc

theorem excludes11 : Excludes (corners 3) :=
  Jet.Accelerated.exclusion prepared11 cubic11 SmallSign.Fast.atlas11

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.excludes11
