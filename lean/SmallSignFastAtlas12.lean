import SmallSignFastPairs12K0A
import SmallSignFastPairs12K0B
import SmallSignFastPairs12K1A
import SmallSignFastPairs12K1B
import SmallSignFastPairs12K2A
import SmallSignFastPairs12K2B
import SmallSignFastPairs12K3A
import SmallSignFastPairs12K3B

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem atlas12_0 : Atlas model12_0 :=
  assemble
    signed12_0_0.1 signed12_0_0.2 signed12_0_1.1 signed12_0_1.2
    signed12_0_2.1 signed12_0_2.2 signed12_0_3.1 signed12_0_3.2
    signed12_0_4.1 signed12_0_4.2 signed12_0_5.1 signed12_0_5.2
    signed12_0_6.1 signed12_0_6.2 signed12_0_7.1 signed12_0_7.2
    signed12_0_8.1 signed12_0_8.2 signed12_0_9.1 signed12_0_9.2
    signed12_0_10.1 signed12_0_10.2 signed12_0_11.1 signed12_0_11.2
    signed12_0_12.1 signed12_0_12.2 signed12_0_13.1 signed12_0_13.2
    signed12_0_14.1 signed12_0_14.2 signed12_0_15.1 signed12_0_15.2
    signed12_0_16.1 signed12_0_16.2 signed12_0_17.1 signed12_0_17.2

theorem atlas12_1 : Atlas model12_1 :=
  assemble
    signed12_1_0.1 signed12_1_0.2 signed12_1_1.1 signed12_1_1.2
    signed12_1_2.1 signed12_1_2.2 signed12_1_3.1 signed12_1_3.2
    signed12_1_4.1 signed12_1_4.2 signed12_1_5.1 signed12_1_5.2
    signed12_1_6.1 signed12_1_6.2 signed12_1_7.1 signed12_1_7.2
    signed12_1_8.1 signed12_1_8.2 signed12_1_9.1 signed12_1_9.2
    signed12_1_10.1 signed12_1_10.2 signed12_1_11.1 signed12_1_11.2
    signed12_1_12.1 signed12_1_12.2 signed12_1_13.1 signed12_1_13.2
    signed12_1_14.1 signed12_1_14.2 signed12_1_15.1 signed12_1_15.2
    signed12_1_16.1 signed12_1_16.2 signed12_1_17.1 signed12_1_17.2

theorem atlas12_2 : Atlas model12_2 :=
  assemble
    signed12_2_0.1 signed12_2_0.2 signed12_2_1.1 signed12_2_1.2
    signed12_2_2.1 signed12_2_2.2 signed12_2_3.1 signed12_2_3.2
    signed12_2_4.1 signed12_2_4.2 signed12_2_5.1 signed12_2_5.2
    signed12_2_6.1 signed12_2_6.2 signed12_2_7.1 signed12_2_7.2
    signed12_2_8.1 signed12_2_8.2 signed12_2_9.1 signed12_2_9.2
    signed12_2_10.1 signed12_2_10.2 signed12_2_11.1 signed12_2_11.2
    signed12_2_12.1 signed12_2_12.2 signed12_2_13.1 signed12_2_13.2
    signed12_2_14.1 signed12_2_14.2 signed12_2_15.1 signed12_2_15.2
    signed12_2_16.1 signed12_2_16.2 signed12_2_17.1 signed12_2_17.2

theorem atlas12_3 : Atlas model12_3 :=
  assemble
    signed12_3_0.1 signed12_3_0.2 signed12_3_1.1 signed12_3_1.2
    signed12_3_2.1 signed12_3_2.2 signed12_3_3.1 signed12_3_3.2
    signed12_3_4.1 signed12_3_4.2 signed12_3_5.1 signed12_3_5.2
    signed12_3_6.1 signed12_3_6.2 signed12_3_7.1 signed12_3_7.2
    signed12_3_8.1 signed12_3_8.2 signed12_3_9.1 signed12_3_9.2
    signed12_3_10.1 signed12_3_10.2 signed12_3_11.1 signed12_3_11.2
    signed12_3_12.1 signed12_3_12.2 signed12_3_13.1 signed12_3_13.2
    signed12_3_14.1 signed12_3_14.2 signed12_3_15.1 signed12_3_15.2
    signed12_3_16.1 signed12_3_16.2 signed12_3_17.1 signed12_3_17.2

theorem atlas12 : ∀ k, Atlas (models12 k) := by
  intro k
  fin_cases k
  · exact atlas12_0
  · exact atlas12_1
  · exact atlas12_2
  · exact atlas12_3

end

#print axioms atlas12_0
#print axioms atlas12_1
#print axioms atlas12_2
#print axioms atlas12_3
#print axioms atlas12

end KuramotoCore.Round12.SmallSign.Fast
