import SmallSignFastPairs23K0A
import SmallSignFastPairs23K0B
import SmallSignFastPairs23K1A
import SmallSignFastPairs23K1B
import SmallSignFastPairs23K2A
import SmallSignFastPairs23K2B
import SmallSignFastPairs23K3A
import SmallSignFastPairs23K3B

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem atlas23_0 : Atlas model23_0 :=
  assemble
    signed23_0_0.1 signed23_0_0.2 signed23_0_1.1 signed23_0_1.2
    signed23_0_2.1 signed23_0_2.2 signed23_0_3.1 signed23_0_3.2
    signed23_0_4.1 signed23_0_4.2 signed23_0_5.1 signed23_0_5.2
    signed23_0_6.1 signed23_0_6.2 signed23_0_7.1 signed23_0_7.2
    signed23_0_8.1 signed23_0_8.2 signed23_0_9.1 signed23_0_9.2
    signed23_0_10.1 signed23_0_10.2 signed23_0_11.1 signed23_0_11.2
    signed23_0_12.1 signed23_0_12.2 signed23_0_13.1 signed23_0_13.2
    signed23_0_14.1 signed23_0_14.2 signed23_0_15.1 signed23_0_15.2
    signed23_0_16.1 signed23_0_16.2 signed23_0_17.1 signed23_0_17.2

theorem atlas23_1 : Atlas model23_1 :=
  assemble
    signed23_1_0.1 signed23_1_0.2 signed23_1_1.1 signed23_1_1.2
    signed23_1_2.1 signed23_1_2.2 signed23_1_3.1 signed23_1_3.2
    signed23_1_4.1 signed23_1_4.2 signed23_1_5.1 signed23_1_5.2
    signed23_1_6.1 signed23_1_6.2 signed23_1_7.1 signed23_1_7.2
    signed23_1_8.1 signed23_1_8.2 signed23_1_9.1 signed23_1_9.2
    signed23_1_10.1 signed23_1_10.2 signed23_1_11.1 signed23_1_11.2
    signed23_1_12.1 signed23_1_12.2 signed23_1_13.1 signed23_1_13.2
    signed23_1_14.1 signed23_1_14.2 signed23_1_15.1 signed23_1_15.2
    signed23_1_16.1 signed23_1_16.2 signed23_1_17.1 signed23_1_17.2

theorem atlas23_2 : Atlas model23_2 :=
  assemble
    signed23_2_0.1 signed23_2_0.2 signed23_2_1.1 signed23_2_1.2
    signed23_2_2.1 signed23_2_2.2 signed23_2_3.1 signed23_2_3.2
    signed23_2_4.1 signed23_2_4.2 signed23_2_5.1 signed23_2_5.2
    signed23_2_6.1 signed23_2_6.2 signed23_2_7.1 signed23_2_7.2
    signed23_2_8.1 signed23_2_8.2 signed23_2_9.1 signed23_2_9.2
    signed23_2_10.1 signed23_2_10.2 signed23_2_11.1 signed23_2_11.2
    signed23_2_12.1 signed23_2_12.2 signed23_2_13.1 signed23_2_13.2
    signed23_2_14.1 signed23_2_14.2 signed23_2_15.1 signed23_2_15.2
    signed23_2_16.1 signed23_2_16.2 signed23_2_17.1 signed23_2_17.2

theorem atlas23_3 : Atlas model23_3 :=
  assemble
    signed23_3_0.1 signed23_3_0.2 signed23_3_1.1 signed23_3_1.2
    signed23_3_2.1 signed23_3_2.2 signed23_3_3.1 signed23_3_3.2
    signed23_3_4.1 signed23_3_4.2 signed23_3_5.1 signed23_3_5.2
    signed23_3_6.1 signed23_3_6.2 signed23_3_7.1 signed23_3_7.2
    signed23_3_8.1 signed23_3_8.2 signed23_3_9.1 signed23_3_9.2
    signed23_3_10.1 signed23_3_10.2 signed23_3_11.1 signed23_3_11.2
    signed23_3_12.1 signed23_3_12.2 signed23_3_13.1 signed23_3_13.2
    signed23_3_14.1 signed23_3_14.2 signed23_3_15.1 signed23_3_15.2
    signed23_3_16.1 signed23_3_16.2 signed23_3_17.1 signed23_3_17.2

theorem atlas23 : ∀ k, Atlas (models23 k) := by
  intro k
  fin_cases k
  · exact atlas23_0
  · exact atlas23_1
  · exact atlas23_2
  · exact atlas23_3

end

#print axioms atlas23_0
#print axioms atlas23_1
#print axioms atlas23_2
#print axioms atlas23_3
#print axioms atlas23

end KuramotoCore.Round12.SmallSign.Fast
