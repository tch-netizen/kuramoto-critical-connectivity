import SmallSignFastPairs21K0A
import SmallSignFastPairs21K0B
import SmallSignFastPairs21K1A
import SmallSignFastPairs21K1B
import SmallSignFastPairs21K2A
import SmallSignFastPairs21K2B
import SmallSignFastPairs21K3A
import SmallSignFastPairs21K3B

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem atlas21_0 : Atlas model21_0 :=
  assemble
    signed21_0_0.1 signed21_0_0.2 signed21_0_1.1 signed21_0_1.2
    signed21_0_2.1 signed21_0_2.2 signed21_0_3.1 signed21_0_3.2
    signed21_0_4.1 signed21_0_4.2 signed21_0_5.1 signed21_0_5.2
    signed21_0_6.1 signed21_0_6.2 signed21_0_7.1 signed21_0_7.2
    signed21_0_8.1 signed21_0_8.2 signed21_0_9.1 signed21_0_9.2
    signed21_0_10.1 signed21_0_10.2 signed21_0_11.1 signed21_0_11.2
    signed21_0_12.1 signed21_0_12.2 signed21_0_13.1 signed21_0_13.2
    signed21_0_14.1 signed21_0_14.2 signed21_0_15.1 signed21_0_15.2
    signed21_0_16.1 signed21_0_16.2 signed21_0_17.1 signed21_0_17.2

theorem atlas21_1 : Atlas model21_1 :=
  assemble
    signed21_1_0.1 signed21_1_0.2 signed21_1_1.1 signed21_1_1.2
    signed21_1_2.1 signed21_1_2.2 signed21_1_3.1 signed21_1_3.2
    signed21_1_4.1 signed21_1_4.2 signed21_1_5.1 signed21_1_5.2
    signed21_1_6.1 signed21_1_6.2 signed21_1_7.1 signed21_1_7.2
    signed21_1_8.1 signed21_1_8.2 signed21_1_9.1 signed21_1_9.2
    signed21_1_10.1 signed21_1_10.2 signed21_1_11.1 signed21_1_11.2
    signed21_1_12.1 signed21_1_12.2 signed21_1_13.1 signed21_1_13.2
    signed21_1_14.1 signed21_1_14.2 signed21_1_15.1 signed21_1_15.2
    signed21_1_16.1 signed21_1_16.2 signed21_1_17.1 signed21_1_17.2

theorem atlas21_2 : Atlas model21_2 :=
  assemble
    signed21_2_0.1 signed21_2_0.2 signed21_2_1.1 signed21_2_1.2
    signed21_2_2.1 signed21_2_2.2 signed21_2_3.1 signed21_2_3.2
    signed21_2_4.1 signed21_2_4.2 signed21_2_5.1 signed21_2_5.2
    signed21_2_6.1 signed21_2_6.2 signed21_2_7.1 signed21_2_7.2
    signed21_2_8.1 signed21_2_8.2 signed21_2_9.1 signed21_2_9.2
    signed21_2_10.1 signed21_2_10.2 signed21_2_11.1 signed21_2_11.2
    signed21_2_12.1 signed21_2_12.2 signed21_2_13.1 signed21_2_13.2
    signed21_2_14.1 signed21_2_14.2 signed21_2_15.1 signed21_2_15.2
    signed21_2_16.1 signed21_2_16.2 signed21_2_17.1 signed21_2_17.2

theorem atlas21_3 : Atlas model21_3 :=
  assemble
    signed21_3_0.1 signed21_3_0.2 signed21_3_1.1 signed21_3_1.2
    signed21_3_2.1 signed21_3_2.2 signed21_3_3.1 signed21_3_3.2
    signed21_3_4.1 signed21_3_4.2 signed21_3_5.1 signed21_3_5.2
    signed21_3_6.1 signed21_3_6.2 signed21_3_7.1 signed21_3_7.2
    signed21_3_8.1 signed21_3_8.2 signed21_3_9.1 signed21_3_9.2
    signed21_3_10.1 signed21_3_10.2 signed21_3_11.1 signed21_3_11.2
    signed21_3_12.1 signed21_3_12.2 signed21_3_13.1 signed21_3_13.2
    signed21_3_14.1 signed21_3_14.2 signed21_3_15.1 signed21_3_15.2
    signed21_3_16.1 signed21_3_16.2 signed21_3_17.1 signed21_3_17.2

theorem atlas21 : ∀ k, Atlas (models21 k) := by
  intro k
  fin_cases k
  · exact atlas21_0
  · exact atlas21_1
  · exact atlas21_2
  · exact atlas21_3

end

#print axioms atlas21_0
#print axioms atlas21_1
#print axioms atlas21_2
#print axioms atlas21_3
#print axioms atlas21

end KuramotoCore.Round12.SmallSign.Fast
