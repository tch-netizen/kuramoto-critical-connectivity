import SmallPermit25
import SmallArcRow25
import SmallSignFastAtlas25
import SmallJetFastBridge

namespace KuramotoCore.Round12.SmallArc

theorem excludes25 : Excludes (corners 9) :=
  Jet.Accelerated.exclusion prepared25 cubic25 SmallSign.Fast.atlas25

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.excludes25
