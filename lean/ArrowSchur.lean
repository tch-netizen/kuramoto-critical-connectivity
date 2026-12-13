import QuarterCycleGate

open scoped BigOperators

noncomputable section

namespace KuramotoCore.QuarterKernel

def arrowForm {m : ℕ} (d : ℝ) (a b : Fin m → ℝ) (t : ℝ) (v : Fin m → ℝ) : ℝ :=
  d*t^2+2*t*(∑ i,b i*v i)+(∑ i,a i*(v i)^2)

theorem arrow_zero_diagonal_coupling {m : ℕ} (d : ℝ) (a b : Fin m → ℝ)
    (hPSD : ∀ t v,0≤arrowForm d a b t v) (i : Fin m) (hai : a i=0) : b i=0 := by
  classical
  have hp : ∀ s : ℝ,0≤(0 : ℝ)*(s*s)+(2*b i)*s+d := by
    intro s
    have hh := hPSD 1 (fun j => if j=i then s else 0)
    simp [arrowForm,hai] at hh
    nlinarith only [hh]
  have hd := discrim_le_zero hp
  unfold discrim at hd
  nlinarith only [hd,sq_nonneg (b i)]

theorem arrow_square_identity {m : ℕ} (d : ℝ) (a b : Fin m → ℝ)
    (hzero : ∀ i,a i=0 → b i=0) (t : ℝ) (v : Fin m → ℝ) :
    arrowForm d a b t v=
      (d-∑ i,(b i)^2/a i)*t^2+∑ i,a i*(v i+t*b i/a i)^2 := by
  have hp (i : Fin m) : a i*(v i+t*b i/a i)^2=
      a i*(v i)^2+2*t*(b i*v i)+((b i)^2/a i)*t^2 := by
    by_cases ha : a i=0
    · simp [ha,hzero i ha]
    · field_simp
      ring
  simp_rw [hp,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  unfold arrowForm
  ring

theorem arrow_psd_iff_budget {m : ℕ} (d : ℝ) (a b : Fin m → ℝ)
    (ha : ∀ i,0≤a i) :
    (∀ t v,0≤arrowForm d a b t v) ↔
      (∀ i,a i=0 → b i=0) ∧ (∑ i,(b i)^2/a i)≤d := by
  constructor
  · intro hPSD
    have hz : ∀ i,a i=0 → b i=0 := arrow_zero_diagonal_coupling d a b hPSD
    refine ⟨hz,?_⟩
    have hh := hPSD 1 (fun i => -(b i/a i))
    rw [arrow_square_identity d a b hz] at hh
    simp only [one_pow,mul_one,one_mul,neg_add_cancel,zero_pow (by decide : 2≠0),
      mul_zero,Finset.sum_const_zero,add_zero] at hh
    linarith only [hh]
  · rintro ⟨hz,hbudget⟩ t v
    rw [arrow_square_identity d a b hz]
    apply add_nonneg
    · exact mul_nonneg (sub_nonneg.mpr hbudget) (sq_nonneg t)
    · exact Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (sq_nonneg _))

/-- The fixed-mass moment model uses genuine arrow PSD constraints even when a
quarter profile has zero norm. Zero diagonal coordinates require zero coupling;
division by zero is never used as a substitute for that condition. -/
theorem arrow_budget_of_psd {m : ℕ} (d : ℝ) (a b : Fin m → ℝ)
    (ha : ∀ i,0≤a i) (hPSD : ∀ t v,0≤arrowForm d a b t v) :
    (∑ i,(b i)^2/a i)≤d := ((arrow_psd_iff_budget d a b ha).mp hPSD).2

end KuramotoCore.QuarterKernel

end

#print axioms KuramotoCore.QuarterKernel.arrow_zero_diagonal_coupling
#print axioms KuramotoCore.QuarterKernel.arrow_psd_iff_budget
