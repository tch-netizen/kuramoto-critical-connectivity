import QuarterSixModes

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

def weightedSquare {m : ℕ} (w a : Fin m → ℝ) : ℝ := ∑ i, w i*(a i)^2
def weightedPair {m : ℕ} (w a v : Fin m → ℝ) : ℝ := ∑ i, w i*a i*v i

noncomputable def cubicNormal {m k : ℕ} (wA : Fin m → ℝ) (wC : Fin k → ℝ)
    (u : ℝ) (a : Fin m → ℝ) (c : Fin k → ℝ) : ℝ :=
  (u/2)*(weightedSquare wA a-weightedSquare wC c)

def cubicNormalHessian {m k : ℕ} (wA : Fin m → ℝ) (wC : Fin k → ℝ)
    (u : ℝ) (a : Fin m → ℝ) (c : Fin k → ℝ)
    (du : ℝ) (va : Fin m → ℝ) (vc : Fin k → ℝ) : ℝ :=
  u*(weightedSquare wA va-weightedSquare wC vc)+
    2*du*(weightedPair wA a va-weightedPair wC c vc)

/-- Exact factorization of the quarter-cycle cubic when the two fixed quarters
receive balanced flow. The varying profiles may have arbitrary finite support. -/
theorem balanced_cubic_factorization {m k : ℕ} (wA : Fin m → ℝ) (wC : Fin k → ℝ)
    (a : Fin m → ℝ) (c : Fin k → ℝ) (b d : ℝ)
    (hbalance : (∑ i, wA i)=(∑ i, wC i)) :
    (∑ i, wA i*((a i-b)^3-(a i-d)^3))-
      (∑ i, wC i*((c i-b)^3-(c i-d)^3)) =
      6*cubicNormal wA wC (d-b) (fun i => a i-(b+d)/2) (fun i => c i-(b+d)/2) := by
  have hid (x : ℝ) : (x-b)^3-(x-d)^3 =
      3*(d-b)*(x-(b+d)/2)^2+(d-b)^3/4 := by ring
  simp_rw [hid,mul_add]
  simp only [Finset.sum_add_distrib,← Finset.sum_mul]
  rw [hbalance]
  unfold cubicNormal weightedSquare
  simp only [Finset.mul_sum]
  have hA : (∑ i, wA i*(3*(d-b)*(a i-(b+d)/2)^2)) =
      3*(d-b)*(∑ i, wA i*(a i-(b+d)/2)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hC : (∑ i, wC i*(3*(d-b)*(c i-(b+d)/2)^2)) =
      3*(d-b)*(∑ i, wC i*(c i-(b+d)/2)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hA,hC]
  ring

theorem weightedSquare_affine {m : ℕ} (w a v : Fin m → ℝ) (t : ℝ) :
    weightedSquare w (fun i => a i+t*v i)=
      weightedSquare w a+2*t*weightedPair w a v+t^2*weightedSquare w v := by
  unfold weightedSquare weightedPair
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Exact polynomial expansion certifies that cubicNormalHessian is the
second-order directional coefficient, with no derivative convention hidden. -/
theorem cubicNormal_affine_expansion {m k : ℕ} (wA : Fin m → ℝ) (wC : Fin k → ℝ)
    (u : ℝ) (a : Fin m → ℝ) (c : Fin k → ℝ)
    (du : ℝ) (va : Fin m → ℝ) (vc : Fin k → ℝ) (t : ℝ) :
    cubicNormal wA wC (u+t*du) (fun i => a i+t*va i) (fun i => c i+t*vc i) =
      cubicNormal wA wC u a c+
      t*((du/2)*(weightedSquare wA a-weightedSquare wC c)+
        u*(weightedPair wA a va-weightedPair wC c vc))+
      (t^2/2)*cubicNormalHessian wA wC u a c du va vc+
      (t^3*du/2)*(weightedSquare wA va-weightedSquare wC vc) := by
  unfold cubicNormal cubicNormalHessian
  rw [weightedSquare_affine,weightedSquare_affine]
  ring

/-- Positivity of the cubic Hessian forces zero relative soft displacement.
Only subspaces containing the constant profiles are tested; the actual profiles
must belong to those subspaces. This covers arbitrary internal soft profiles,
not merely componentwise constants or a preselected S7 shape. -/
theorem cubicNormal_psd_only_zero {m k : ℕ} (wA : Fin m → ℝ) (wC : Fin k → ℝ)
    (iA : Fin m) (iC : Fin k) (hWA : ∀ i, 0 < wA i) (hWC : ∀ i, 0 < wC i)
    (A : Submodule ℝ (Fin m → ℝ)) (C : Submodule ℝ (Fin k → ℝ))
    (hAone : (fun _ => (1 : ℝ)) ∈ A) (hCone : (fun _ => (1 : ℝ)) ∈ C)
    (u : ℝ) (a : Fin m → ℝ) (c : Fin k → ℝ) (ha : a∈A) (hc : c∈C)
    (hPSD : ∀ du va, va∈A → ∀ vc, vc∈C →
      0 ≤ cubicNormalHessian wA wC u a c du va vc) :
    u=0 ∧ (∀ i, a i=0) ∧ (∀ i, c i=0) := by
  have hsumA : 0 < ∑ i, wA i := by
    apply Finset.sum_pos'
    · intro i hi
      exact (hWA i).le
    · exact ⟨iA,Finset.mem_univ _,hWA iA⟩
  have hsumC : 0 < ∑ i, wC i := by
    apply Finset.sum_pos'
    · intro i hi
      exact (hWC i).le
    · exact ⟨iC,Finset.mem_univ _,hWC iC⟩
  have hpos : 0 ≤ u*(∑ i, wA i) := by
    simpa [cubicNormalHessian,weightedSquare,weightedPair] using
      hPSD 0 (fun _ => 1) hAone 0 C.zero_mem
  have hneg : 0 ≤ (-u)*(∑ i, wC i) := by
    simpa [cubicNormalHessian,weightedSquare,weightedPair,neg_mul] using
      hPSD 0 0 A.zero_mem (fun _ => 1) hCone
  have hu : u=0 := by
    have h1 := (mul_nonneg_iff_of_pos_right hsumA).mp hpos
    have h2 := (mul_nonneg_iff_of_pos_right hsumC).mp hneg
    linarith only [h1,h2]
  have hqa0 : 0 ≤ weightedSquare wA a := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hWA i).le (sq_nonneg _))
  have hqc0 : 0 ≤ weightedSquare wC c := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hWC i).le (sq_nonneg _))
  have hqa : weightedSquare wA a=0 := by
    have hh := hPSD (-1) a ha 0 C.zero_mem
    have hid : weightedPair wA a a=weightedSquare wA a := by
      unfold weightedPair weightedSquare
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hz : weightedPair wC c 0=0 := by simp [weightedPair]
    simp only [cubicNormalHessian,hu,zero_mul,zero_add,hid,hz,sub_zero] at hh
    linarith only [hh,hqa0]
  have hqc : weightedSquare wC c=0 := by
    have hh := hPSD 1 0 A.zero_mem c hc
    have hid : weightedPair wC c c=weightedSquare wC c := by
      unfold weightedPair weightedSquare
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hz : weightedPair wA a 0=0 := by simp [weightedPair]
    simp only [cubicNormalHessian,hu,zero_mul,zero_add,hid,hz,zero_sub] at hh
    linarith only [hh,hqc0]
  refine ⟨hu,?_,?_⟩
  · intro i
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hWA j).le (sq_nonneg (a j)))).mp hqa i (Finset.mem_univ i)
    have hs := (mul_eq_zero.mp hh).resolve_left (hWA i).ne'
    nlinarith only [hs]
  · intro i
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hWC j).le (sq_nonneg (c j)))).mp hqc i (Finset.mem_univ i)
    have hs := (mul_eq_zero.mp hh).resolve_left (hWC i).ne'
    nlinarith only [hs]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.balanced_cubic_factorization
#print axioms KuramotoCore.QuarterKernel.cubicNormal_affine_expansion
#print axioms KuramotoCore.QuarterKernel.cubicNormal_psd_only_zero
