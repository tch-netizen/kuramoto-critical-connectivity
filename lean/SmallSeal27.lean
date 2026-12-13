import SmallPermit27
import SmallArcRow27
import SmallSignFastAtlas27
import SmallJetFastBridge

namespace KuramotoCore.Round12.SmallArc

theorem excludes27 : Excludes (corners 11) :=
  Jet.Accelerated.exclusion prepared27 cubic27 SmallSign.Fast.atlas27

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.excludes27
