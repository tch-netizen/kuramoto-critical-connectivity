import SmallSignFastPairs27K0A
import SmallSignFastPairs27K0B
import SmallSignFastPairs27K1A
import SmallSignFastPairs27K1B
import SmallSignFastPairs27K2A
import SmallSignFastPairs27K2B
import SmallSignFastPairs27K3A
import SmallSignFastPairs27K3B

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem atlas27_0 : Atlas model27_0 :=
  assemble
    signed27_0_0.1 signed27_0_0.2 signed27_0_1.1 signed27_0_1.2
    signed27_0_2.1 signed27_0_2.2 signed27_0_3.1 signed27_0_3.2
    signed27_0_4.1 signed27_0_4.2 signed27_0_5.1 signed27_0_5.2
    signed27_0_6.1 signed27_0_6.2 signed27_0_7.1 signed27_0_7.2
    signed27_0_8.1 signed27_0_8.2 signed27_0_9.1 signed27_0_9.2
    signed27_0_10.1 signed27_0_10.2 signed27_0_11.1 signed27_0_11.2
    signed27_0_12.1 signed27_0_12.2 signed27_0_13.1 signed27_0_13.2
    signed27_0_14.1 signed27_0_14.2 signed27_0_15.1 signed27_0_15.2
    signed27_0_16.1 signed27_0_16.2 signed27_0_17.1 signed27_0_17.2

theorem atlas27_1 : Atlas model27_1 :=
  assemble
    signed27_1_0.1 signed27_1_0.2 signed27_1_1.1 signed27_1_1.2
    signed27_1_2.1 signed27_1_2.2 signed27_1_3.1 signed27_1_3.2
    signed27_1_4.1 signed27_1_4.2 signed27_1_5.1 signed27_1_5.2
    signed27_1_6.1 signed27_1_6.2 signed27_1_7.1 signed27_1_7.2
    signed27_1_8.1 signed27_1_8.2 signed27_1_9.1 signed27_1_9.2
    signed27_1_10.1 signed27_1_10.2 signed27_1_11.1 signed27_1_11.2
    signed27_1_12.1 signed27_1_12.2 signed27_1_13.1 signed27_1_13.2
    signed27_1_14.1 signed27_1_14.2 signed27_1_15.1 signed27_1_15.2
    signed27_1_16.1 signed27_1_16.2 signed27_1_17.1 signed27_1_17.2

theorem atlas27_2 : Atlas model27_2 :=
  assemble
    signed27_2_0.1 signed27_2_0.2 signed27_2_1.1 signed27_2_1.2
    signed27_2_2.1 signed27_2_2.2 signed27_2_3.1 signed27_2_3.2
    signed27_2_4.1 signed27_2_4.2 signed27_2_5.1 signed27_2_5.2
    signed27_2_6.1 signed27_2_6.2 signed27_2_7.1 signed27_2_7.2
    signed27_2_8.1 signed27_2_8.2 signed27_2_9.1 signed27_2_9.2
    signed27_2_10.1 signed27_2_10.2 signed27_2_11.1 signed27_2_11.2
    signed27_2_12.1 signed27_2_12.2 signed27_2_13.1 signed27_2_13.2
    signed27_2_14.1 signed27_2_14.2 signed27_2_15.1 signed27_2_15.2
    signed27_2_16.1 signed27_2_16.2 signed27_2_17.1 signed27_2_17.2

theorem atlas27_3 : Atlas model27_3 :=
  assemble
    signed27_3_0.1 signed27_3_0.2 signed27_3_1.1 signed27_3_1.2
    signed27_3_2.1 signed27_3_2.2 signed27_3_3.1 signed27_3_3.2
    signed27_3_4.1 signed27_3_4.2 signed27_3_5.1 signed27_3_5.2
    signed27_3_6.1 signed27_3_6.2 signed27_3_7.1 signed27_3_7.2
    signed27_3_8.1 signed27_3_8.2 signed27_3_9.1 signed27_3_9.2
    signed27_3_10.1 signed27_3_10.2 signed27_3_11.1 signed27_3_11.2
    signed27_3_12.1 signed27_3_12.2 signed27_3_13.1 signed27_3_13.2
    signed27_3_14.1 signed27_3_14.2 signed27_3_15.1 signed27_3_15.2
    signed27_3_16.1 signed27_3_16.2 signed27_3_17.1 signed27_3_17.2

theorem atlas27 : ∀ k, Atlas (models27 k) := by
  intro k
  fin_cases k
  · exact atlas27_0
  · exact atlas27_1
  · exact atlas27_2
  · exact atlas27_3

end

#print axioms atlas27_0
#print axioms atlas27_1
#print axioms atlas27_2
#print axioms atlas27_3
#print axioms atlas27

end KuramotoCore.Round12.SmallSign.Fast
