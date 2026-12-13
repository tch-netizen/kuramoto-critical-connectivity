import SmallSignFastPairs24K0A
import SmallSignFastPairs24K0B
import SmallSignFastPairs24K1A
import SmallSignFastPairs24K1B
import SmallSignFastPairs24K2A
import SmallSignFastPairs24K2B
import SmallSignFastPairs24K3A
import SmallSignFastPairs24K3B

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem atlas24_0 : Atlas model24_0 :=
  assemble
    signed24_0_0.1 signed24_0_0.2 signed24_0_1.1 signed24_0_1.2
    signed24_0_2.1 signed24_0_2.2 signed24_0_3.1 signed24_0_3.2
    signed24_0_4.1 signed24_0_4.2 signed24_0_5.1 signed24_0_5.2
    signed24_0_6.1 signed24_0_6.2 signed24_0_7.1 signed24_0_7.2
    signed24_0_8.1 signed24_0_8.2 signed24_0_9.1 signed24_0_9.2
    signed24_0_10.1 signed24_0_10.2 signed24_0_11.1 signed24_0_11.2
    signed24_0_12.1 signed24_0_12.2 signed24_0_13.1 signed24_0_13.2
    signed24_0_14.1 signed24_0_14.2 signed24_0_15.1 signed24_0_15.2
    signed24_0_16.1 signed24_0_16.2 signed24_0_17.1 signed24_0_17.2

theorem atlas24_1 : Atlas model24_1 :=
  assemble
    signed24_1_0.1 signed24_1_0.2 signed24_1_1.1 signed24_1_1.2
    signed24_1_2.1 signed24_1_2.2 signed24_1_3.1 signed24_1_3.2
    signed24_1_4.1 signed24_1_4.2 signed24_1_5.1 signed24_1_5.2
    signed24_1_6.1 signed24_1_6.2 signed24_1_7.1 signed24_1_7.2
    signed24_1_8.1 signed24_1_8.2 signed24_1_9.1 signed24_1_9.2
    signed24_1_10.1 signed24_1_10.2 signed24_1_11.1 signed24_1_11.2
    signed24_1_12.1 signed24_1_12.2 signed24_1_13.1 signed24_1_13.2
    signed24_1_14.1 signed24_1_14.2 signed24_1_15.1 signed24_1_15.2
    signed24_1_16.1 signed24_1_16.2 signed24_1_17.1 signed24_1_17.2

theorem atlas24_2 : Atlas model24_2 :=
  assemble
    signed24_2_0.1 signed24_2_0.2 signed24_2_1.1 signed24_2_1.2
    signed24_2_2.1 signed24_2_2.2 signed24_2_3.1 signed24_2_3.2
    signed24_2_4.1 signed24_2_4.2 signed24_2_5.1 signed24_2_5.2
    signed24_2_6.1 signed24_2_6.2 signed24_2_7.1 signed24_2_7.2
    signed24_2_8.1 signed24_2_8.2 signed24_2_9.1 signed24_2_9.2
    signed24_2_10.1 signed24_2_10.2 signed24_2_11.1 signed24_2_11.2
    signed24_2_12.1 signed24_2_12.2 signed24_2_13.1 signed24_2_13.2
    signed24_2_14.1 signed24_2_14.2 signed24_2_15.1 signed24_2_15.2
    signed24_2_16.1 signed24_2_16.2 signed24_2_17.1 signed24_2_17.2

theorem atlas24_3 : Atlas model24_3 :=
  assemble
    signed24_3_0.1 signed24_3_0.2 signed24_3_1.1 signed24_3_1.2
    signed24_3_2.1 signed24_3_2.2 signed24_3_3.1 signed24_3_3.2
    signed24_3_4.1 signed24_3_4.2 signed24_3_5.1 signed24_3_5.2
    signed24_3_6.1 signed24_3_6.2 signed24_3_7.1 signed24_3_7.2
    signed24_3_8.1 signed24_3_8.2 signed24_3_9.1 signed24_3_9.2
    signed24_3_10.1 signed24_3_10.2 signed24_3_11.1 signed24_3_11.2
    signed24_3_12.1 signed24_3_12.2 signed24_3_13.1 signed24_3_13.2
    signed24_3_14.1 signed24_3_14.2 signed24_3_15.1 signed24_3_15.2
    signed24_3_16.1 signed24_3_16.2 signed24_3_17.1 signed24_3_17.2

theorem atlas24 : ∀ k, Atlas (models24 k) := by
  intro k
  fin_cases k
  · exact atlas24_0
  · exact atlas24_1
  · exact atlas24_2
  · exact atlas24_3

end

#print axioms atlas24_0
#print axioms atlas24_1
#print axioms atlas24_2
#print axioms atlas24_3
#print axioms atlas24

end KuramotoCore.Round12.SmallSign.Fast
