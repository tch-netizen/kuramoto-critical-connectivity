import RootResponseBounds0
import RootResponseBounds1
import RootResponseBounds2
import RootStrayCompatibility

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootResponseControl

theorem bary_abs_bound (f r : Fin 4→ℝ) (M : ℝ)
    (hr : ∀v,0≤r v) (hs : (∑v,r v)=1) (hf : ∀v,|f v|≤M) :
    |∑v,r v*f v|≤M := by
  calc
    _ ≤ ∑v,|r v*f v| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑v,r v*|f v| := by simp_rw [abs_mul,abs_of_nonneg (hr _)]
    _ ≤ ∑v,r v*M := Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hf v) (hr v))
    _ = M := by rw [← Finset.sum_mul,hs,one_mul]

noncomputable def baryMatrix (D : Fin 4→Matrix (Fin 5) (Fin 5) ℝ) (r : Fin 4→ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ := fun i j => ∑v,r v*D v i j

noncomputable def cosResponse (s : Fin 3) (r : Fin 4→ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  ![baryMatrix (RootMass0.cosMatrix S7Explicit.canonicalQ) r,
    baryMatrix (RootMass1.cosMatrix S7Explicit.canonicalQ) r,
    baryMatrix (RootMass2.cosMatrix S7Explicit.canonicalQ) r] s

theorem cos_entry_bound (s : Fin 3) (r : Fin 4→ℝ) (hr : ∀v,0≤r v) (hs : (∑v,r v)=1)
    (i j : Fin 5) : |cosResponse s r i j|≤2 := by
  fin_cases s
  · exact bary_abs_bound (fun v => RootMass0.cosMatrix S7Explicit.canonicalQ v i j) r 2 hr hs
      (fun v => RootResponseBounds0.cos_vertex_entry_bound _ RootCriticalAliases.root_box v i j)
  · exact bary_abs_bound (fun v => RootMass1.cosMatrix S7Explicit.canonicalQ v i j) r 2 hr hs
      (fun v => RootResponseBounds1.cos_vertex_entry_bound _ RootCriticalAliases.root_box v i j)
  · exact bary_abs_bound (fun v => RootMass2.cosMatrix S7Explicit.canonicalQ v i j) r 2 hr hs
      (fun v => RootResponseBounds2.cos_vertex_entry_bound _ RootCriticalAliases.root_box v i j)

theorem cos_column_bound (s : Fin 3) (r : Fin 4→ℝ) (hr : ∀v,0≤r v) (hs : (∑v,r v)=1)
    (i : Fin 5) : |cosResponse s r i 0|≤1 := by
  fin_cases s
  · exact bary_abs_bound (fun v => RootMass0.cosMatrix S7Explicit.canonicalQ v i 0) r 1 hr hs
      (fun v => RootResponseBounds0.cos_vertex_column_bound _ RootCriticalAliases.root_box v i)
  · exact bary_abs_bound (fun v => RootMass1.cosMatrix S7Explicit.canonicalQ v i 0) r 1 hr hs
      (fun v => RootResponseBounds1.cos_vertex_column_bound _ RootCriticalAliases.root_box v i)
  · exact bary_abs_bound (fun v => RootMass2.cosMatrix S7Explicit.canonicalQ v i 0) r 1 hr hs
      (fun v => RootResponseBounds2.cos_vertex_column_bound _ RootCriticalAliases.root_box v i)

theorem cos_row_bound (s : Fin 3) (r : Fin 4→ℝ) (hr : ∀v,0≤r v) (hs : (∑v,r v)=1)
    (j : Fin 5) : |cosResponse s r 0 j|≤1 := by
  fin_cases s
  · exact bary_abs_bound (fun v => RootMass0.cosMatrix S7Explicit.canonicalQ v 0 j) r 1 hr hs
      (fun v => RootResponseBounds0.cos_vertex_row_bound _ RootCriticalAliases.root_box v j)
  · exact bary_abs_bound (fun v => RootMass1.cosMatrix S7Explicit.canonicalQ v 0 j) r 1 hr hs
      (fun v => RootResponseBounds1.cos_vertex_row_bound _ RootCriticalAliases.root_box v j)
  · exact bary_abs_bound (fun v => RootMass2.cosMatrix S7Explicit.canonicalQ v 0 j) r 1 hr hs
      (fun v => RootResponseBounds2.cos_vertex_row_bound _ RootCriticalAliases.root_box v j)

theorem cos_leading_bound (s : Fin 3) (r : Fin 4→ℝ) (hr : ∀v,0≤r v) (hs : (∑v,r v)=1) :
    (1/4:ℝ)≤cosResponse s r 0 0 := by
  fin_cases s
  · exact (RootStray0.cos_weight_bounds _ RootCriticalAliases.root_box r hr hs).1
  · exact (RootStray1.cos_weight_bounds _ RootCriticalAliases.root_box r hr hs).1
  · exact (RootStray2.cos_weight_bounds _ RootCriticalAliases.root_box r hr hs).1

noncomputable def sinResponse (s : Fin 3) (r : Fin 4→ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  ![baryMatrix (RootMass0.sinMatrix S7Explicit.canonicalQ) r,
    baryMatrix (RootMass1.sinMatrix S7Explicit.canonicalQ) r,
    baryMatrix (RootMass2.sinMatrix S7Explicit.canonicalQ) r] s

theorem sin_entry_bound (s : Fin 3) (r : Fin 4→ℝ) (hr : ∀v,0≤r v) (hs : (∑v,r v)=1)
    (i j : Fin 5) : |sinResponse s r i j|≤2 := by
  fin_cases s
  · exact bary_abs_bound (fun v => RootMass0.sinMatrix S7Explicit.canonicalQ v i j) r 2 hr hs
      (fun v => RootResponseBounds0.sin_vertex_entry_bound _ RootCriticalAliases.root_box v i j)
  · exact bary_abs_bound (fun v => RootMass1.sinMatrix S7Explicit.canonicalQ v i j) r 2 hr hs
      (fun v => RootResponseBounds1.sin_vertex_entry_bound _ RootCriticalAliases.root_box v i j)
  · exact bary_abs_bound (fun v => RootMass2.sinMatrix S7Explicit.canonicalQ v i j) r 2 hr hs
      (fun v => RootResponseBounds2.sin_vertex_entry_bound _ RootCriticalAliases.root_box v i j)

theorem sin_column_bound (s : Fin 3) (r : Fin 4→ℝ) (hr : ∀v,0≤r v) (hs : (∑v,r v)=1)
    (i : Fin 5) : |sinResponse s r i 0|≤1 := by
  fin_cases s
  · exact bary_abs_bound (fun v => RootMass0.sinMatrix S7Explicit.canonicalQ v i 0) r 1 hr hs
      (fun v => RootResponseBounds0.sin_vertex_column_bound _ RootCriticalAliases.root_box v i)
  · exact bary_abs_bound (fun v => RootMass1.sinMatrix S7Explicit.canonicalQ v i 0) r 1 hr hs
      (fun v => RootResponseBounds1.sin_vertex_column_bound _ RootCriticalAliases.root_box v i)
  · exact bary_abs_bound (fun v => RootMass2.sinMatrix S7Explicit.canonicalQ v i 0) r 1 hr hs
      (fun v => RootResponseBounds2.sin_vertex_column_bound _ RootCriticalAliases.root_box v i)

theorem sin_row_bound (s : Fin 3) (r : Fin 4→ℝ) (hr : ∀v,0≤r v) (hs : (∑v,r v)=1)
    (j : Fin 5) : |sinResponse s r 0 j|≤1 := by
  fin_cases s
  · exact bary_abs_bound (fun v => RootMass0.sinMatrix S7Explicit.canonicalQ v 0 j) r 1 hr hs
      (fun v => RootResponseBounds0.sin_vertex_row_bound _ RootCriticalAliases.root_box v j)
  · exact bary_abs_bound (fun v => RootMass1.sinMatrix S7Explicit.canonicalQ v 0 j) r 1 hr hs
      (fun v => RootResponseBounds1.sin_vertex_row_bound _ RootCriticalAliases.root_box v j)
  · exact bary_abs_bound (fun v => RootMass2.sinMatrix S7Explicit.canonicalQ v 0 j) r 1 hr hs
      (fun v => RootResponseBounds2.sin_vertex_row_bound _ RootCriticalAliases.root_box v j)

theorem sin_leading_bound (s : Fin 3) (r : Fin 4→ℝ) (hr : ∀v,0≤r v) (hs : (∑v,r v)=1) :
    (1/4:ℝ)≤sinResponse s r 0 0 := by
  fin_cases s
  · exact (RootStray0.sin_weight_bounds _ RootCriticalAliases.root_box r hr hs).1
  · exact (RootStray1.sin_weight_bounds _ RootCriticalAliases.root_box r hr hs).1
  · exact (RootStray2.sin_weight_bounds _ RootCriticalAliases.root_box r hr hs).1

end KuramotoCore.QuarterKernel.RootResponseControl
#print axioms KuramotoCore.QuarterKernel.RootResponseControl.cos_entry_bound
#print axioms KuramotoCore.QuarterKernel.RootResponseControl.sin_entry_bound
