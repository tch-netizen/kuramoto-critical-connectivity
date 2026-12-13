import SmallSignFastPairs11K0A
import SmallSignFastPairs11K0B
import SmallSignFastPairs11K1A
import SmallSignFastPairs11K1B
import SmallSignFastPairs11K2A
import SmallSignFastPairs11K2B
import SmallSignFastPairs11K3A
import SmallSignFastPairs11K3B

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem atlas11_0 : Atlas model11_0 :=
  assemble
    signed11_0_0.1 signed11_0_0.2 signed11_0_1.1 signed11_0_1.2
    signed11_0_2.1 signed11_0_2.2 signed11_0_3.1 signed11_0_3.2
    signed11_0_4.1 signed11_0_4.2 signed11_0_5.1 signed11_0_5.2
    signed11_0_6.1 signed11_0_6.2 signed11_0_7.1 signed11_0_7.2
    signed11_0_8.1 signed11_0_8.2 signed11_0_9.1 signed11_0_9.2
    signed11_0_10.1 signed11_0_10.2 signed11_0_11.1 signed11_0_11.2
    signed11_0_12.1 signed11_0_12.2 signed11_0_13.1 signed11_0_13.2
    signed11_0_14.1 signed11_0_14.2 signed11_0_15.1 signed11_0_15.2
    signed11_0_16.1 signed11_0_16.2 signed11_0_17.1 signed11_0_17.2

theorem atlas11_1 : Atlas model11_1 :=
  assemble
    signed11_1_0.1 signed11_1_0.2 signed11_1_1.1 signed11_1_1.2
    signed11_1_2.1 signed11_1_2.2 signed11_1_3.1 signed11_1_3.2
    signed11_1_4.1 signed11_1_4.2 signed11_1_5.1 signed11_1_5.2
    signed11_1_6.1 signed11_1_6.2 signed11_1_7.1 signed11_1_7.2
    signed11_1_8.1 signed11_1_8.2 signed11_1_9.1 signed11_1_9.2
    signed11_1_10.1 signed11_1_10.2 signed11_1_11.1 signed11_1_11.2
    signed11_1_12.1 signed11_1_12.2 signed11_1_13.1 signed11_1_13.2
    signed11_1_14.1 signed11_1_14.2 signed11_1_15.1 signed11_1_15.2
    signed11_1_16.1 signed11_1_16.2 signed11_1_17.1 signed11_1_17.2

theorem atlas11_2 : Atlas model11_2 :=
  assemble
    signed11_2_0.1 signed11_2_0.2 signed11_2_1.1 signed11_2_1.2
    signed11_2_2.1 signed11_2_2.2 signed11_2_3.1 signed11_2_3.2
    signed11_2_4.1 signed11_2_4.2 signed11_2_5.1 signed11_2_5.2
    signed11_2_6.1 signed11_2_6.2 signed11_2_7.1 signed11_2_7.2
    signed11_2_8.1 signed11_2_8.2 signed11_2_9.1 signed11_2_9.2
    signed11_2_10.1 signed11_2_10.2 signed11_2_11.1 signed11_2_11.2
    signed11_2_12.1 signed11_2_12.2 signed11_2_13.1 signed11_2_13.2
    signed11_2_14.1 signed11_2_14.2 signed11_2_15.1 signed11_2_15.2
    signed11_2_16.1 signed11_2_16.2 signed11_2_17.1 signed11_2_17.2

theorem atlas11_3 : Atlas model11_3 :=
  assemble
    signed11_3_0.1 signed11_3_0.2 signed11_3_1.1 signed11_3_1.2
    signed11_3_2.1 signed11_3_2.2 signed11_3_3.1 signed11_3_3.2
    signed11_3_4.1 signed11_3_4.2 signed11_3_5.1 signed11_3_5.2
    signed11_3_6.1 signed11_3_6.2 signed11_3_7.1 signed11_3_7.2
    signed11_3_8.1 signed11_3_8.2 signed11_3_9.1 signed11_3_9.2
    signed11_3_10.1 signed11_3_10.2 signed11_3_11.1 signed11_3_11.2
    signed11_3_12.1 signed11_3_12.2 signed11_3_13.1 signed11_3_13.2
    signed11_3_14.1 signed11_3_14.2 signed11_3_15.1 signed11_3_15.2
    signed11_3_16.1 signed11_3_16.2 signed11_3_17.1 signed11_3_17.2

theorem atlas11 : ∀ k, Atlas (models11 k) := by
  intro k
  fin_cases k
  · exact atlas11_0
  · exact atlas11_1
  · exact atlas11_2
  · exact atlas11_3

end

#print axioms atlas11_0
#print axioms atlas11_1
#print axioms atlas11_2
#print axioms atlas11_3
#print axioms atlas11

end KuramotoCore.Round12.SmallSign.Fast
