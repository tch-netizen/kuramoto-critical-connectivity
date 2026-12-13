import RootResponseBarycentric
import ResponseSoftHard

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootResponseControl

theorem cos_normalized_bounds (s : Fin 3) (r : Fin 4→ℝ) (hr : ∀v,0≤r v) (hs : (∑v,r v)=1) :
    (∀i,|responseSoftVector (cosResponse s r) i|≤4) ∧
    (∀i j,|responseHardMatrix (cosResponse s r) i j|≤6) := by
  constructor
  · intro i
    have h := responseSoftVector_bound (cosResponse s r) (cos_leading_bound s r hr hs) 1
      (by norm_num) i (cos_column_bound s r hr hs i)
    norm_num at h
    exact h
  · intro i j
    have h := responseHardMatrix_bound (cosResponse s r) (cos_leading_bound s r hr hs) 2 1
      (by norm_num) i j (cos_entry_bound s r hr hs i j)
      (cos_column_bound s r hr hs i) (cos_row_bound s r hr hs j)
    norm_num at h
    exact h

theorem sin_normalized_bounds (s : Fin 3) (r : Fin 4→ℝ) (hr : ∀v,0≤r v) (hs : (∑v,r v)=1) :
    (∀i,|responseSoftVector (sinResponse s r) i|≤4) ∧
    (∀i j,|responseHardMatrix (sinResponse s r) i j|≤6) := by
  constructor
  · intro i
    have h := responseSoftVector_bound (sinResponse s r) (sin_leading_bound s r hr hs) 1
      (by norm_num) i (sin_column_bound s r hr hs i)
    norm_num at h
    exact h
  · intro i j
    have h := responseHardMatrix_bound (sinResponse s r) (sin_leading_bound s r hr hs) 2 1
      (by norm_num) i j (sin_entry_bound s r hr hs i j)
      (sin_column_bound s r hr hs i) (sin_row_bound s r hr hs j)
    norm_num at h
    exact h

end KuramotoCore.QuarterKernel.RootResponseControl
#print axioms KuramotoCore.QuarterKernel.RootResponseControl.cos_normalized_bounds
#print axioms KuramotoCore.QuarterKernel.RootResponseControl.sin_normalized_bounds
