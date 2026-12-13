import SmallSignFastPairs00K0A
import SmallSignFastPairs00K0B
import SmallSignFastPairs00K1A
import SmallSignFastPairs00K1B
import SmallSignFastPairs00K2A
import SmallSignFastPairs00K2B
import SmallSignFastPairs00K3A
import SmallSignFastPairs00K3B

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem atlas00_0 : Atlas model00_0 :=
  assemble
    signed00_0_0.1 signed00_0_0.2 signed00_0_1.1 signed00_0_1.2
    signed00_0_2.1 signed00_0_2.2 signed00_0_3.1 signed00_0_3.2
    signed00_0_4.1 signed00_0_4.2 signed00_0_5.1 signed00_0_5.2
    signed00_0_6.1 signed00_0_6.2 signed00_0_7.1 signed00_0_7.2
    signed00_0_8.1 signed00_0_8.2 signed00_0_9.1 signed00_0_9.2
    signed00_0_10.1 signed00_0_10.2 signed00_0_11.1 signed00_0_11.2
    signed00_0_12.1 signed00_0_12.2 signed00_0_13.1 signed00_0_13.2
    signed00_0_14.1 signed00_0_14.2 signed00_0_15.1 signed00_0_15.2
    signed00_0_16.1 signed00_0_16.2 signed00_0_17.1 signed00_0_17.2

theorem atlas00_1 : Atlas model00_1 :=
  assemble
    signed00_1_0.1 signed00_1_0.2 signed00_1_1.1 signed00_1_1.2
    signed00_1_2.1 signed00_1_2.2 signed00_1_3.1 signed00_1_3.2
    signed00_1_4.1 signed00_1_4.2 signed00_1_5.1 signed00_1_5.2
    signed00_1_6.1 signed00_1_6.2 signed00_1_7.1 signed00_1_7.2
    signed00_1_8.1 signed00_1_8.2 signed00_1_9.1 signed00_1_9.2
    signed00_1_10.1 signed00_1_10.2 signed00_1_11.1 signed00_1_11.2
    signed00_1_12.1 signed00_1_12.2 signed00_1_13.1 signed00_1_13.2
    signed00_1_14.1 signed00_1_14.2 signed00_1_15.1 signed00_1_15.2
    signed00_1_16.1 signed00_1_16.2 signed00_1_17.1 signed00_1_17.2

theorem atlas00_2 : Atlas model00_2 :=
  assemble
    signed00_2_0.1 signed00_2_0.2 signed00_2_1.1 signed00_2_1.2
    signed00_2_2.1 signed00_2_2.2 signed00_2_3.1 signed00_2_3.2
    signed00_2_4.1 signed00_2_4.2 signed00_2_5.1 signed00_2_5.2
    signed00_2_6.1 signed00_2_6.2 signed00_2_7.1 signed00_2_7.2
    signed00_2_8.1 signed00_2_8.2 signed00_2_9.1 signed00_2_9.2
    signed00_2_10.1 signed00_2_10.2 signed00_2_11.1 signed00_2_11.2
    signed00_2_12.1 signed00_2_12.2 signed00_2_13.1 signed00_2_13.2
    signed00_2_14.1 signed00_2_14.2 signed00_2_15.1 signed00_2_15.2
    signed00_2_16.1 signed00_2_16.2 signed00_2_17.1 signed00_2_17.2

theorem atlas00_3 : Atlas model00_3 :=
  assemble
    signed00_3_0.1 signed00_3_0.2 signed00_3_1.1 signed00_3_1.2
    signed00_3_2.1 signed00_3_2.2 signed00_3_3.1 signed00_3_3.2
    signed00_3_4.1 signed00_3_4.2 signed00_3_5.1 signed00_3_5.2
    signed00_3_6.1 signed00_3_6.2 signed00_3_7.1 signed00_3_7.2
    signed00_3_8.1 signed00_3_8.2 signed00_3_9.1 signed00_3_9.2
    signed00_3_10.1 signed00_3_10.2 signed00_3_11.1 signed00_3_11.2
    signed00_3_12.1 signed00_3_12.2 signed00_3_13.1 signed00_3_13.2
    signed00_3_14.1 signed00_3_14.2 signed00_3_15.1 signed00_3_15.2
    signed00_3_16.1 signed00_3_16.2 signed00_3_17.1 signed00_3_17.2

theorem atlas00 : ∀ k, Atlas (models00 k) := by
  intro k
  fin_cases k
  · exact atlas00_0
  · exact atlas00_1
  · exact atlas00_2
  · exact atlas00_3

end

#print axioms atlas00_0
#print axioms atlas00_1
#print axioms atlas00_2
#print axioms atlas00_3
#print axioms atlas00

end KuramotoCore.Round12.SmallSign.Fast
