import QuarterMomentSDP

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

theorem normalized_profile_product (a t N E : ℝ) (hN : N≠0) :
    (a/N)*(N*t/E)=a*t/E := by
  calc
    _=((a/N)*N)*t/E := by ring
    _=_ := by rw [div_mul_cancel₀ a hN]

theorem cosineMoment_div (Z C : Fin 4 → ℝ) (E : ℝ) (i : Fin 4) :
    cosineMoment (fun j => Z j/E) (fun j => C j/E) i=cosineMoment Z C i/E := by
  fin_cases i
  · change -(C 0/E)+C 3/E=(-C 0+C 3)/E
    ring
  · change 2*(Z 1/E)-C 0/E-C 1/E=(2*Z 1-C 0-C 1)/E
    ring
  · change -(C 1/E)+C 2/E=(-C 1+C 2)/E
    ring
  · change -2*(Z 3/E)+C 3/E+C 2/E=(-2*Z 3+C 3+C 2)/E
    ring

theorem sineMoment_div (Z C : Fin 4 → ℝ) (E : ℝ) (i : Fin 4) :
    sineMoment (fun j => Z j/E) (fun j => C j/E) i=sineMoment Z C i/E := by
  fin_cases i
  · change -2*(Z 0/E)+C 0/E+C 3/E=(-2*Z 0+C 0+C 3)/E
    ring
  · change C 0/E-C 1/E=(C 0-C 1)/E
    ring
  · change 2*(Z 2/E)-C 1/E-C 2/E=(2*Z 2-C 1-C 2)/E
    ring
  · change C 3/E-C 2/E=(C 3-C 2)/E
    ring

theorem covariance_normalization (S T Z C : Fin 4 → ℝ) (N E : ℝ) (hN : N≠0)
    (e : Fin 4) (y : Fin 2 → ℝ) :
    covarianceQuad (fun i => S i/N) (fun i => N*T i/E) (fun i => Z i/E) (fun i => C i/E) e y=
      ((S (edgeRight e)*T (edgeLeft e)-Z (edgeLeft e))*(y 0)^2+
      2*C e*y 0*y 1+(S (edgeLeft e)*T (edgeRight e)-Z (edgeRight e))*(y 1)^2)/E := by
  unfold covarianceQuad
  rw [normalized_profile_product _ _ _ _ hN,normalized_profile_product _ _ _ _ hN]
  ring

theorem response_normalization (S T V : Fin 4 → ℝ) (N E ω : ℝ)
    (hN : N≠0) (hE : E≠0) (y : Fin 5 → ℝ) :
    responseQuad (fun i => S i/N) (fun i => N*T i/E) (fun i => V i/E) ω y=
      (ω*E*(y 0)^2+2*y 0*(∑ i,V i*y i.succ)+∑ i,S i*T i*(y i.succ)^2)/E := by
  have h1 : (∑ i,V i/E*y i.succ)=(∑ i,V i*y i.succ)/E := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  have h2 : (∑ i,(S i/N)*(N*T i/E)*(y i.succ)^2)=(∑ i,S i*T i*(y i.succ)^2)/E := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [normalized_profile_product _ _ _ _ hN]
    ring
  unfold responseQuad
  rw [h1,h2]
  field_simp [hE]
  ring

/-- Pure algebraic normalization of finite-profile Gram and response data.
The raw inequalities are explicit assumptions; no physical transfer is assumed. -/
theorem momentFeasible_of_raw (S T Z C lo hi : Fin 4 → ℝ) (N E ω : ℝ)
    (hN : 0<N) (hE : 0<E) (hT : ∀ i,0≤T i) (henergy : (∑ i,S i*T i)=E)
    (hl : ∀ i,N*lo i*T i≤Z i) (hu : ∀ i,Z i≤N*hi i*T i)
    (hcov : ∀ e (y : Fin 2 → ℝ),0≤
      (S (edgeRight e)*T (edgeLeft e)-Z (edgeLeft e))*(y 0)^2+
      2*C e*y 0*y 1+(S (edgeLeft e)*T (edgeRight e)-Z (edgeRight e))*(y 1)^2)
    (hcos : ∀ y : Fin 5 → ℝ,0≤ω*E*(y 0)^2+
      2*y 0*(∑ i,cosineMoment Z C i*y i.succ)+∑ i,S i*T i*(y i.succ)^2)
    (hsin : ∀ y : Fin 5 → ℝ,0≤ω*E*(y 0)^2+
      2*y 0*(∑ i,sineMoment Z C i*y i.succ)+∑ i,S i*T i*(y i.succ)^2) :
    MomentFeasible (fun i => S i/N) lo hi (fun i => N*T i/E)
      (fun i => Z i/E) (fun i => C i/E) ω := by
  have hn := ne_of_gt hN
  have he := ne_of_gt hE
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact div_nonneg (mul_nonneg hN.le (hT i)) hE.le
  · intro i
    have hh := div_le_div_of_nonneg_right (hl i) hE.le
    convert hh using 1
    ring
  · intro i
    have hh := div_le_div_of_nonneg_right (hu i) hE.le
    convert hh using 1
    ring
  · simp_rw [normalized_profile_product _ _ _ _ hn]
    rw [← Finset.sum_div,henergy,div_self he]
  · intro e y
    rw [covariance_normalization S T Z C N E hn]
    exact div_nonneg (hcov e y) hE.le
  · intro y
    have hc : cosineMoment (fun i => Z i/E) (fun i => C i/E)=(fun i => cosineMoment Z C i/E) :=
      funext (cosineMoment_div Z C E)
    rw [hc,response_normalization S T (cosineMoment Z C) N E ω hn he]
    exact div_nonneg (hcos y) hE.le
  · intro y
    have hs : sineMoment (fun i => Z i/E) (fun i => C i/E)=(fun i => sineMoment Z C i/E) :=
      funext (sineMoment_div Z C E)
    rw [hs,response_normalization S T (sineMoment Z C) N E ω hn he]
    exact div_nonneg (hsin y) hE.le

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.momentFeasible_of_raw
