import Hull700Coeffs
import Hull700RowPlan

namespace KuramotoCore.Round12.Hull

set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 12000000

private theorem a_check (k : Fin 4) : testCircle priceA700.a k := by
  fin_cases k <;> decide +kernel

private theorem b_check (k : Fin 4) : testCircle priceB700.a k := by
  fin_cases k <;> decide +kernel

theorem nonnegA700 (x : ℝ) : 0≤priceA700.data.A x :=
  (testCircle_sound a_check x).le

theorem nonnegB700 (x : ℝ) : 0≤priceB700.data.A x :=
  (testCircle_sound b_check x).le

private theorem at_lo (i : Fin 8) : plane700 priceA700 priceB700 i 9000 := by
  fin_cases i <;> decide +kernel

private theorem at_hi (i : Fin 8) : plane700 priceA700 priceB700 i 10000 := by
  fin_cases i <;> decide +kernel

theorem rows700 : Rows700 priceA700.data priceB700.data :=
  allPlanes700 (fun i=>⟨at_lo i,at_hi i⟩)

#print axioms nonnegA700
#print axioms nonnegB700
#print axioms rows700

end KuramotoCore.Round12.Hull
