import MixedRowParent

open scoped BigOperators

namespace KuramotoCore.IdealStar

theorem mixed_numerator_nonpos {E O u v A B μ : ℝ}
    (hE : 0<E) (hO : 0<O) (hu : 0≤u) (hv : 0≤v)
    (huA : u≤A) (hvB : v≤B) (hAu : A+u≤2*E) (hBv : B+v≤2*O)
    (hd : μ≤A+B) (hmargin : E^3+O^3<4*E*O*(μ-E-O)) :
    mixedNumerator E O u v A B≤0 := by
  have hupper := mixed_numerator_upper hE.le hO.le hu hv huA hvB hAu hBv
  have hdegree := mul_le_mul_of_nonneg_left hd (by positivity : 0≤4*E*O)
  have hc : E^3+O^3-4*E*O*(A+B-E-O)≤0 := by nlinarith only [hmargin,hdegree]
  exact hupper.trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg u) (sq_nonneg v)) hc)

theorem mixed_schur_identity (E O W0 W1 W2 W3 c s r : ℝ)
    (hr : r≠0) (hc : W0-W2=r*c) (hs : W1-W3=r*s) (hunit : c^2+s^2=1) :
    mixedNumerator E O |W0-W2| |W1-W3| (W0+W2) (W1+W3)=
      r^3*(O^3*(c^2*(r^2-(W0+W2)^2)/r)+E^3*(s^2*(r^2-(W1+W3)^2)/r)) := by
  have hrad : (r*c)^2+(r*s)^2=r^2 := by
    calc
      _ = r^2*(c^2+s^2) := by ring
      _ = r^2 := by rw [hunit,mul_one]
  unfold mixedNumerator
  simp only [sq_abs,hc,hs]
  rw [hrad]
  field_simp
  ring

theorem schur_negative_of_mixed_numerator {E O W0 W1 W2 W3 c s r : ℝ}
    (hr : 0<r) (hc : W0-W2=r*c) (hs : W1-W3=r*s) (hunit : c^2+s^2=1)
    (hneg : mixedNumerator E O |W0-W2| |W1-W3| (W0+W2) (W1+W3)<0) :
    O^3*(c^2*(r^2-(W0+W2)^2)/r)+E^3*(s^2*(r^2-(W1+W3)^2)/r)<0 := by
  rw [mixed_schur_identity E O W0 W1 W2 W3 c s r hr.ne' hc hs hunit] at hneg
  exact neg_of_mul_neg_right hneg (pow_nonneg hr.le 3)

theorem schur_nonpos_of_mixed_numerator {E O W0 W1 W2 W3 c s r : ℝ}
    (hr : 0<r) (hc : W0-W2=r*c) (hs : W1-W3=r*s) (hunit : c^2+s^2=1)
    (hneg : mixedNumerator E O |W0-W2| |W1-W3| (W0+W2) (W1+W3)≤0) :
    O^3*(c^2*(r^2-(W0+W2)^2)/r)+E^3*(s^2*(r^2-(W1+W3)^2)/r)≤0 := by
  rw [mixed_schur_identity E O W0 W1 W2 W3 c s r hr.ne' hc hs hunit] at hneg
  exact nonpos_of_mul_nonpos_right hneg (pow_pos hr 3)

theorem schur_mixture_impossible {I : Type*} [Fintype I]
    (E O : ℝ) (hE : 0≤E) (hO : 0≤O) (a f0 f1 : I→ℝ)
    (ha : ∀ i,0≤a i)
    (hrow : ∀ i,O^3*f0 i+E^3*f1 i≤0)
    (hstrict : ∃ i,0<a i ∧ O^3*f0 i+E^3*f1 i<0)
    (hs0 : 0≤∑ i,a i*f0 i) (hs1 : 0≤∑ i,a i*f1 i) : False := by
  classical
  have hsum : (∑ i,a i*(O^3*f0 i+E^3*f1 i))<0 := by
    apply Finset.sum_neg'
    · intro i hi
      exact mul_nonpos_of_nonneg_of_nonpos (ha i) (hrow i)
    · obtain ⟨i,hai,hri⟩ := hstrict
      exact ⟨i,Finset.mem_univ i,mul_neg_of_pos_of_neg hai hri⟩
  have hid : (∑ i,a i*(O^3*f0 i+E^3*f1 i))=
      O^3*(∑ i,a i*f0 i)+E^3*(∑ i,a i*f1 i) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hnonneg := add_nonneg (mul_nonneg (pow_nonneg hO 3) hs0)
    (mul_nonneg (pow_nonneg hE 3) hs1)
  rw [hid] at hsum
  linarith

end KuramotoCore.IdealStar

#print axioms KuramotoCore.IdealStar.mixed_schur_identity
#print axioms KuramotoCore.IdealStar.schur_mixture_impossible
