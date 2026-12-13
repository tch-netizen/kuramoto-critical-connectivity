import SmallSignFastPairs01K0A
import SmallSignFastPairs01K0B
import SmallSignFastPairs01K1A
import SmallSignFastPairs01K1B
import SmallSignFastPairs01K2A
import SmallSignFastPairs01K2B
import SmallSignFastPairs01K3A
import SmallSignFastPairs01K3B

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem atlas01_0 : Atlas model01_0 :=
  assemble
    signed01_0_0.1 signed01_0_0.2 signed01_0_1.1 signed01_0_1.2
    signed01_0_2.1 signed01_0_2.2 signed01_0_3.1 signed01_0_3.2
    signed01_0_4.1 signed01_0_4.2 signed01_0_5.1 signed01_0_5.2
    signed01_0_6.1 signed01_0_6.2 signed01_0_7.1 signed01_0_7.2
    signed01_0_8.1 signed01_0_8.2 signed01_0_9.1 signed01_0_9.2
    signed01_0_10.1 signed01_0_10.2 signed01_0_11.1 signed01_0_11.2
    signed01_0_12.1 signed01_0_12.2 signed01_0_13.1 signed01_0_13.2
    signed01_0_14.1 signed01_0_14.2 signed01_0_15.1 signed01_0_15.2
    signed01_0_16.1 signed01_0_16.2 signed01_0_17.1 signed01_0_17.2

theorem atlas01_1 : Atlas model01_1 :=
  assemble
    signed01_1_0.1 signed01_1_0.2 signed01_1_1.1 signed01_1_1.2
    signed01_1_2.1 signed01_1_2.2 signed01_1_3.1 signed01_1_3.2
    signed01_1_4.1 signed01_1_4.2 signed01_1_5.1 signed01_1_5.2
    signed01_1_6.1 signed01_1_6.2 signed01_1_7.1 signed01_1_7.2
    signed01_1_8.1 signed01_1_8.2 signed01_1_9.1 signed01_1_9.2
    signed01_1_10.1 signed01_1_10.2 signed01_1_11.1 signed01_1_11.2
    signed01_1_12.1 signed01_1_12.2 signed01_1_13.1 signed01_1_13.2
    signed01_1_14.1 signed01_1_14.2 signed01_1_15.1 signed01_1_15.2
    signed01_1_16.1 signed01_1_16.2 signed01_1_17.1 signed01_1_17.2

theorem atlas01_2 : Atlas model01_2 :=
  assemble
    signed01_2_0.1 signed01_2_0.2 signed01_2_1.1 signed01_2_1.2
    signed01_2_2.1 signed01_2_2.2 signed01_2_3.1 signed01_2_3.2
    signed01_2_4.1 signed01_2_4.2 signed01_2_5.1 signed01_2_5.2
    signed01_2_6.1 signed01_2_6.2 signed01_2_7.1 signed01_2_7.2
    signed01_2_8.1 signed01_2_8.2 signed01_2_9.1 signed01_2_9.2
    signed01_2_10.1 signed01_2_10.2 signed01_2_11.1 signed01_2_11.2
    signed01_2_12.1 signed01_2_12.2 signed01_2_13.1 signed01_2_13.2
    signed01_2_14.1 signed01_2_14.2 signed01_2_15.1 signed01_2_15.2
    signed01_2_16.1 signed01_2_16.2 signed01_2_17.1 signed01_2_17.2

theorem atlas01_3 : Atlas model01_3 :=
  assemble
    signed01_3_0.1 signed01_3_0.2 signed01_3_1.1 signed01_3_1.2
    signed01_3_2.1 signed01_3_2.2 signed01_3_3.1 signed01_3_3.2
    signed01_3_4.1 signed01_3_4.2 signed01_3_5.1 signed01_3_5.2
    signed01_3_6.1 signed01_3_6.2 signed01_3_7.1 signed01_3_7.2
    signed01_3_8.1 signed01_3_8.2 signed01_3_9.1 signed01_3_9.2
    signed01_3_10.1 signed01_3_10.2 signed01_3_11.1 signed01_3_11.2
    signed01_3_12.1 signed01_3_12.2 signed01_3_13.1 signed01_3_13.2
    signed01_3_14.1 signed01_3_14.2 signed01_3_15.1 signed01_3_15.2
    signed01_3_16.1 signed01_3_16.2 signed01_3_17.1 signed01_3_17.2

theorem atlas01 : ∀ k, Atlas (models01 k) := by
  intro k
  fin_cases k
  · exact atlas01_0
  · exact atlas01_1
  · exact atlas01_2
  · exact atlas01_3

end

#print axioms atlas01_0
#print axioms atlas01_1
#print axioms atlas01_2
#print axioms atlas01_3
#print axioms atlas01

end KuramotoCore.Round12.SmallSign.Fast
