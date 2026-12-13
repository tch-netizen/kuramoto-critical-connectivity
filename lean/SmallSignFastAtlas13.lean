import SmallSignFastPairs13K0A
import SmallSignFastPairs13K0B
import SmallSignFastPairs13K1A
import SmallSignFastPairs13K1B
import SmallSignFastPairs13K2A
import SmallSignFastPairs13K2B
import SmallSignFastPairs13K3A
import SmallSignFastPairs13K3B

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem atlas13_0 : Atlas model13_0 :=
  assemble
    signed13_0_0.1 signed13_0_0.2 signed13_0_1.1 signed13_0_1.2
    signed13_0_2.1 signed13_0_2.2 signed13_0_3.1 signed13_0_3.2
    signed13_0_4.1 signed13_0_4.2 signed13_0_5.1 signed13_0_5.2
    signed13_0_6.1 signed13_0_6.2 signed13_0_7.1 signed13_0_7.2
    signed13_0_8.1 signed13_0_8.2 signed13_0_9.1 signed13_0_9.2
    signed13_0_10.1 signed13_0_10.2 signed13_0_11.1 signed13_0_11.2
    signed13_0_12.1 signed13_0_12.2 signed13_0_13.1 signed13_0_13.2
    signed13_0_14.1 signed13_0_14.2 signed13_0_15.1 signed13_0_15.2
    signed13_0_16.1 signed13_0_16.2 signed13_0_17.1 signed13_0_17.2

theorem atlas13_1 : Atlas model13_1 :=
  assemble
    signed13_1_0.1 signed13_1_0.2 signed13_1_1.1 signed13_1_1.2
    signed13_1_2.1 signed13_1_2.2 signed13_1_3.1 signed13_1_3.2
    signed13_1_4.1 signed13_1_4.2 signed13_1_5.1 signed13_1_5.2
    signed13_1_6.1 signed13_1_6.2 signed13_1_7.1 signed13_1_7.2
    signed13_1_8.1 signed13_1_8.2 signed13_1_9.1 signed13_1_9.2
    signed13_1_10.1 signed13_1_10.2 signed13_1_11.1 signed13_1_11.2
    signed13_1_12.1 signed13_1_12.2 signed13_1_13.1 signed13_1_13.2
    signed13_1_14.1 signed13_1_14.2 signed13_1_15.1 signed13_1_15.2
    signed13_1_16.1 signed13_1_16.2 signed13_1_17.1 signed13_1_17.2

theorem atlas13_2 : Atlas model13_2 :=
  assemble
    signed13_2_0.1 signed13_2_0.2 signed13_2_1.1 signed13_2_1.2
    signed13_2_2.1 signed13_2_2.2 signed13_2_3.1 signed13_2_3.2
    signed13_2_4.1 signed13_2_4.2 signed13_2_5.1 signed13_2_5.2
    signed13_2_6.1 signed13_2_6.2 signed13_2_7.1 signed13_2_7.2
    signed13_2_8.1 signed13_2_8.2 signed13_2_9.1 signed13_2_9.2
    signed13_2_10.1 signed13_2_10.2 signed13_2_11.1 signed13_2_11.2
    signed13_2_12.1 signed13_2_12.2 signed13_2_13.1 signed13_2_13.2
    signed13_2_14.1 signed13_2_14.2 signed13_2_15.1 signed13_2_15.2
    signed13_2_16.1 signed13_2_16.2 signed13_2_17.1 signed13_2_17.2

theorem atlas13_3 : Atlas model13_3 :=
  assemble
    signed13_3_0.1 signed13_3_0.2 signed13_3_1.1 signed13_3_1.2
    signed13_3_2.1 signed13_3_2.2 signed13_3_3.1 signed13_3_3.2
    signed13_3_4.1 signed13_3_4.2 signed13_3_5.1 signed13_3_5.2
    signed13_3_6.1 signed13_3_6.2 signed13_3_7.1 signed13_3_7.2
    signed13_3_8.1 signed13_3_8.2 signed13_3_9.1 signed13_3_9.2
    signed13_3_10.1 signed13_3_10.2 signed13_3_11.1 signed13_3_11.2
    signed13_3_12.1 signed13_3_12.2 signed13_3_13.1 signed13_3_13.2
    signed13_3_14.1 signed13_3_14.2 signed13_3_15.1 signed13_3_15.2
    signed13_3_16.1 signed13_3_16.2 signed13_3_17.1 signed13_3_17.2

theorem atlas13 : ∀ k, Atlas (models13 k) := by
  intro k
  fin_cases k
  · exact atlas13_0
  · exact atlas13_1
  · exact atlas13_2
  · exact atlas13_3

end

#print axioms atlas13_0
#print axioms atlas13_1
#print axioms atlas13_2
#print axioms atlas13_3
#print axioms atlas13

end KuramotoCore.Round12.SmallSign.Fast
