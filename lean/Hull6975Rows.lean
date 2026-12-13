import Hull6975Coeffs
import Hull6975Defs
import HullBridgeVectors

namespace KuramotoCore.Round12.Hull
open Bridge

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 20000000

private theorem a_check (k : Fin 4) : testCircle6985 priceA6975.a k := by
  fin_cases k <;> decide +kernel

private theorem b_check (k : Fin 4) : testCircle6985 priceB6975.a k := by
  fin_cases k <;> decide +kernel

theorem nonnegA6975 (x : ℝ) : 0≤priceA6975.data.A x :=
  (testCircle6985_sound a_check x).le

theorem nonnegB6975 (x : ℝ) : 0≤priceB6975.data.A x :=
  (testCircle6985_sound b_check x).le

private theorem at_hi (i : Fin 8) : plane plan6975 priceA6975 priceB6975 0 i := by
  fin_cases i <;> decide +kernel

private theorem at_lo (i : Fin 8) : plane plan6975 priceA6975 priceB6975 1 i := by
  fin_cases i <;> decide +kernel

private theorem at_mid (i : Fin 8) : plane plan6975 priceA6975 priceB6975 2 i := by
  fin_cases i <;> decide +kernel

theorem rows6975 : Rows plan6975 priceA6975.data priceB6975.data := by
  apply rows_of_plane
  intro r
  fin_cases r
  · exact at_hi
  · exact at_lo
  · exact at_mid

#print axioms nonnegA6975
#print axioms nonnegB6975
#print axioms rows6975

end KuramotoCore.Round12.Hull
