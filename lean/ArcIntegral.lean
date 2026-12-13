import ArcDefs

namespace KuramotoCore.Round12.Arc

variable {n : ℕ}

theorem meas_congr {f g : Fin n → ℝ} (h : ∀i,f i=g i) : measure f=measure g :=
  congrArg measure (funext h)

theorem meas_le {f g : Fin n → ℝ} (h : ∀i,f i≤g i) : measure f≤measure g := by
  unfold measure Quartic.av
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _=>h i)) (Nat.cast_nonneg n)) (by norm_num)

theorem meas_nonneg {f : Fin n → ℝ} (h : ∀i,0≤f i) : 0≤measure f :=
  mul_nonneg (by norm_num) (Quartic.av_nonneg h)

theorem meas_add (f g : Fin n → ℝ) :
    measure (fun i=>f i+g i)=measure f+measure g := by
  simp only [measure,Quartic.av_add,mul_add]

theorem meas_sub (f g : Fin n → ℝ) :
    measure (fun i=>f i-g i)=measure f-measure g := by
  simp only [measure,Quartic.av_sub,mul_sub]

theorem meas_mul (k : ℝ) (f : Fin n → ℝ) : measure (fun i=>k*f i)=k*measure f := by
  simp only [measure,Quartic.av_mul]
  ring

theorem meas_mul' (f : Fin n → ℝ) (k : ℝ) : measure (fun i=>f i*k)=measure f*k := by
  simp only [measure,Quartic.av_mul']
  ring

theorem meas_div (f : Fin n → ℝ) (k : ℝ) : measure (fun i=>f i/k)=measure f/k := by
  simp only [div_eq_mul_inv,meas_mul']

theorem meas_sum (f : Fin n → Fin 4 → ℝ) :
    measure (fun i=>∑j,f i j)=∑j,measure (fun i=>f i j) := by
  unfold measure Quartic.av
  rw [Finset.sum_comm,Finset.sum_div,Finset.mul_sum]

theorem meas_comm (f : Fin n → Fin n → ℝ) :
    measure (fun i=>measure (f i))=measure (fun j=>measure (fun i=>f i j)) := by
  simp only [measure,Quartic.av_mul]
  rw [Quartic.av_comm f]

theorem meas_pair_bound {f : Fin n → Fin n → ℝ} (h : 0≤∑i,∑j,f i j) :
    0≤measure (fun i=>measure (f i)) := by
  simp only [measure,Quartic.av,←Finset.mul_sum,←Finset.sum_div]
  positivity

theorem meas_zero_point (hn : 0<n) {f : Fin n → ℝ} (hf : ∀i,0≤f i)
    (h : measure f=0) (i : Fin n) : f i=0 := by
  have hh : (0:ℝ)<n := by exact_mod_cast hn
  have hsum : ∑i,f i=0 := by
    unfold measure Quartic.av at h
    exact (div_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))).resolve_right hh.ne'
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _=>hf i)).mp hsum i (Finset.mem_univ _)

end KuramotoCore.Round12.Arc

#print axioms KuramotoCore.Round12.Arc.meas_pair_bound
#print axioms KuramotoCore.Round12.Arc.meas_zero_point
