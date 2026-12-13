import SmallSignFastPairs26K0A
import SmallSignFastPairs26K0B
import SmallSignFastPairs26K1A
import SmallSignFastPairs26K1B
import SmallSignFastPairs26K2A
import SmallSignFastPairs26K2B
import SmallSignFastPairs26K3A
import SmallSignFastPairs26K3B

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem atlas26_0 : Atlas model26_0 :=
  assemble
    signed26_0_0.1 signed26_0_0.2 signed26_0_1.1 signed26_0_1.2
    signed26_0_2.1 signed26_0_2.2 signed26_0_3.1 signed26_0_3.2
    signed26_0_4.1 signed26_0_4.2 signed26_0_5.1 signed26_0_5.2
    signed26_0_6.1 signed26_0_6.2 signed26_0_7.1 signed26_0_7.2
    signed26_0_8.1 signed26_0_8.2 signed26_0_9.1 signed26_0_9.2
    signed26_0_10.1 signed26_0_10.2 signed26_0_11.1 signed26_0_11.2
    signed26_0_12.1 signed26_0_12.2 signed26_0_13.1 signed26_0_13.2
    signed26_0_14.1 signed26_0_14.2 signed26_0_15.1 signed26_0_15.2
    signed26_0_16.1 signed26_0_16.2 signed26_0_17.1 signed26_0_17.2

theorem atlas26_1 : Atlas model26_1 :=
  assemble
    signed26_1_0.1 signed26_1_0.2 signed26_1_1.1 signed26_1_1.2
    signed26_1_2.1 signed26_1_2.2 signed26_1_3.1 signed26_1_3.2
    signed26_1_4.1 signed26_1_4.2 signed26_1_5.1 signed26_1_5.2
    signed26_1_6.1 signed26_1_6.2 signed26_1_7.1 signed26_1_7.2
    signed26_1_8.1 signed26_1_8.2 signed26_1_9.1 signed26_1_9.2
    signed26_1_10.1 signed26_1_10.2 signed26_1_11.1 signed26_1_11.2
    signed26_1_12.1 signed26_1_12.2 signed26_1_13.1 signed26_1_13.2
    signed26_1_14.1 signed26_1_14.2 signed26_1_15.1 signed26_1_15.2
    signed26_1_16.1 signed26_1_16.2 signed26_1_17.1 signed26_1_17.2

theorem atlas26_2 : Atlas model26_2 :=
  assemble
    signed26_2_0.1 signed26_2_0.2 signed26_2_1.1 signed26_2_1.2
    signed26_2_2.1 signed26_2_2.2 signed26_2_3.1 signed26_2_3.2
    signed26_2_4.1 signed26_2_4.2 signed26_2_5.1 signed26_2_5.2
    signed26_2_6.1 signed26_2_6.2 signed26_2_7.1 signed26_2_7.2
    signed26_2_8.1 signed26_2_8.2 signed26_2_9.1 signed26_2_9.2
    signed26_2_10.1 signed26_2_10.2 signed26_2_11.1 signed26_2_11.2
    signed26_2_12.1 signed26_2_12.2 signed26_2_13.1 signed26_2_13.2
    signed26_2_14.1 signed26_2_14.2 signed26_2_15.1 signed26_2_15.2
    signed26_2_16.1 signed26_2_16.2 signed26_2_17.1 signed26_2_17.2

theorem atlas26_3 : Atlas model26_3 :=
  assemble
    signed26_3_0.1 signed26_3_0.2 signed26_3_1.1 signed26_3_1.2
    signed26_3_2.1 signed26_3_2.2 signed26_3_3.1 signed26_3_3.2
    signed26_3_4.1 signed26_3_4.2 signed26_3_5.1 signed26_3_5.2
    signed26_3_6.1 signed26_3_6.2 signed26_3_7.1 signed26_3_7.2
    signed26_3_8.1 signed26_3_8.2 signed26_3_9.1 signed26_3_9.2
    signed26_3_10.1 signed26_3_10.2 signed26_3_11.1 signed26_3_11.2
    signed26_3_12.1 signed26_3_12.2 signed26_3_13.1 signed26_3_13.2
    signed26_3_14.1 signed26_3_14.2 signed26_3_15.1 signed26_3_15.2
    signed26_3_16.1 signed26_3_16.2 signed26_3_17.1 signed26_3_17.2

theorem atlas26 : ∀ k, Atlas (models26 k) := by
  intro k
  fin_cases k
  · exact atlas26_0
  · exact atlas26_1
  · exact atlas26_2
  · exact atlas26_3

end

#print axioms atlas26_0
#print axioms atlas26_1
#print axioms atlas26_2
#print axioms atlas26_3
#print axioms atlas26

end KuramotoCore.Round12.SmallSign.Fast
