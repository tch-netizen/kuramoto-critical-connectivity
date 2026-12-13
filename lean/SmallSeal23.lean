import SmallPermit23
import SmallArcRow23
import SmallSignFastAtlas23
import SmallJetFastBridge

namespace KuramotoCore.Round12.SmallArc

theorem excludes23 : Excludes (corners 7) :=
  Jet.Accelerated.exclusion prepared23 cubic23 SmallSign.Fast.atlas23

end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.excludes23
