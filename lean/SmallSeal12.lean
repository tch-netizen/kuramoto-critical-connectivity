import SmallPermit12
import SmallArcRow12
import SmallSignFastAtlas12
import SmallJetFastBridge

namespace KuramotoCore.Round12.SmallArc

theorem excludes12 : Excludes (corners 4) :=
  Jet.Accelerated.exclusion prepared12 cubic12 SmallSign.Fast.atlas12

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.excludes12
