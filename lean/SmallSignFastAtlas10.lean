import SmallSignFastPairs10K0A
import SmallSignFastPairs10K0B
import SmallSignFastPairs10K1A
import SmallSignFastPairs10K1B
import SmallSignFastPairs10K2A
import SmallSignFastPairs10K2B
import SmallSignFastPairs10K3A
import SmallSignFastPairs10K3B

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem atlas10_0 : Atlas model10_0 :=
  assemble
    signed10_0_0.1 signed10_0_0.2 signed10_0_1.1 signed10_0_1.2
    signed10_0_2.1 signed10_0_2.2 signed10_0_3.1 signed10_0_3.2
    signed10_0_4.1 signed10_0_4.2 signed10_0_5.1 signed10_0_5.2
    signed10_0_6.1 signed10_0_6.2 signed10_0_7.1 signed10_0_7.2
    signed10_0_8.1 signed10_0_8.2 signed10_0_9.1 signed10_0_9.2
    signed10_0_10.1 signed10_0_10.2 signed10_0_11.1 signed10_0_11.2
    signed10_0_12.1 signed10_0_12.2 signed10_0_13.1 signed10_0_13.2
    signed10_0_14.1 signed10_0_14.2 signed10_0_15.1 signed10_0_15.2
    signed10_0_16.1 signed10_0_16.2 signed10_0_17.1 signed10_0_17.2

theorem atlas10_1 : Atlas model10_1 :=
  assemble
    signed10_1_0.1 signed10_1_0.2 signed10_1_1.1 signed10_1_1.2
    signed10_1_2.1 signed10_1_2.2 signed10_1_3.1 signed10_1_3.2
    signed10_1_4.1 signed10_1_4.2 signed10_1_5.1 signed10_1_5.2
    signed10_1_6.1 signed10_1_6.2 signed10_1_7.1 signed10_1_7.2
    signed10_1_8.1 signed10_1_8.2 signed10_1_9.1 signed10_1_9.2
    signed10_1_10.1 signed10_1_10.2 signed10_1_11.1 signed10_1_11.2
    signed10_1_12.1 signed10_1_12.2 signed10_1_13.1 signed10_1_13.2
    signed10_1_14.1 signed10_1_14.2 signed10_1_15.1 signed10_1_15.2
    signed10_1_16.1 signed10_1_16.2 signed10_1_17.1 signed10_1_17.2

theorem atlas10_2 : Atlas model10_2 :=
  assemble
    signed10_2_0.1 signed10_2_0.2 signed10_2_1.1 signed10_2_1.2
    signed10_2_2.1 signed10_2_2.2 signed10_2_3.1 signed10_2_3.2
    signed10_2_4.1 signed10_2_4.2 signed10_2_5.1 signed10_2_5.2
    signed10_2_6.1 signed10_2_6.2 signed10_2_7.1 signed10_2_7.2
    signed10_2_8.1 signed10_2_8.2 signed10_2_9.1 signed10_2_9.2
    signed10_2_10.1 signed10_2_10.2 signed10_2_11.1 signed10_2_11.2
    signed10_2_12.1 signed10_2_12.2 signed10_2_13.1 signed10_2_13.2
    signed10_2_14.1 signed10_2_14.2 signed10_2_15.1 signed10_2_15.2
    signed10_2_16.1 signed10_2_16.2 signed10_2_17.1 signed10_2_17.2

theorem atlas10_3 : Atlas model10_3 :=
  assemble
    signed10_3_0.1 signed10_3_0.2 signed10_3_1.1 signed10_3_1.2
    signed10_3_2.1 signed10_3_2.2 signed10_3_3.1 signed10_3_3.2
    signed10_3_4.1 signed10_3_4.2 signed10_3_5.1 signed10_3_5.2
    signed10_3_6.1 signed10_3_6.2 signed10_3_7.1 signed10_3_7.2
    signed10_3_8.1 signed10_3_8.2 signed10_3_9.1 signed10_3_9.2
    signed10_3_10.1 signed10_3_10.2 signed10_3_11.1 signed10_3_11.2
    signed10_3_12.1 signed10_3_12.2 signed10_3_13.1 signed10_3_13.2
    signed10_3_14.1 signed10_3_14.2 signed10_3_15.1 signed10_3_15.2
    signed10_3_16.1 signed10_3_16.2 signed10_3_17.1 signed10_3_17.2

theorem atlas10 : ∀ k, Atlas (models10 k) := by
  intro k
  fin_cases k
  · exact atlas10_0
  · exact atlas10_1
  · exact atlas10_2
  · exact atlas10_3

end

#print axioms atlas10_0
#print axioms atlas10_1
#print axioms atlas10_2
#print axioms atlas10_3
#print axioms atlas10

end KuramotoCore.Round12.SmallSign.Fast
