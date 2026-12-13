import QuarterMomentNormalization

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

theorem coupling_error_absorb (E H ε A C : ℝ) (hE : 0≤E) (hH : 0≤H)
    (hsmall : ε≤1/100000000000000000000)
    (herr : (A-C)^2≤13107200*ε*E*H)
    (hbudget : 0≤(1+28672*ε)*E+2*A+(1+128*ε)*H) :
    0≤(1001/1000:ℝ)*E+2*C+(1001/1000:ℝ)*H := by
  have hEH : 0≤E*H := mul_nonneg hE hH
  have heh := mul_le_mul_of_nonneg_right hsmall hEH
  have hquad : (A-C)^2≤((E+H)/100000)^2 := by
    nlinarith only [herr,heh,sq_nonneg (E-H),hEH]
  have hsum : 0≤(E+H)/100000 := by positivity
  have hdiff : A-C≤(E+H)/100000 := by
    nlinarith only [hquad,hsum]
  have he := mul_le_mul_of_nonneg_right hsmall hE
  have hh := mul_le_mul_of_nonneg_right hsmall hH
  nlinarith only [hbudget,hdiff,he,hh,hE,hH]

theorem arrow_rescale (S T V : Fin 4 → ℝ) (E α : ℝ) (hα : 0<α)
    (h : ∀ y : Fin 5 → ℝ,0≤α*E*(y 0)^2+
      2*y 0*(∑ i,V i*y i.succ)+α*(∑ i,S i*T i*(y i.succ)^2)) :
    ∀ y : Fin 5 → ℝ,0≤α^2*E*(y 0)^2+
      2*y 0*(∑ i,V i*y i.succ)+∑ i,S i*T i*(y i.succ)^2 := by
  intro y
  let v : Fin 5 → ℝ := Fin.cases (α*y 0) (fun i => y i.succ)
  have hh := h v
  have hv0 : v 0=α*y 0 := rfl
  have hvs (i : Fin 4) : v i.succ=y i.succ := rfl
  simp only [hv0,hvs] at hh
  have he : α*E*(α*y 0)^2+2*(α*y 0)*(∑ i,V i*y i.succ)+α*(∑ i,S i*T i*(y i.succ)^2)=
      α*(α^2*E*(y 0)^2+2*y 0*(∑ i,V i*y i.succ)+∑ i,S i*T i*(y i.succ)^2) := by ring
  rw [he] at hh
  exact (mul_nonneg_iff_of_pos_left hα).mp hh

theorem absorbed_response_below_gap : ((1001/1000:ℝ)^2)<101/100 := by norm_num

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.coupling_error_absorb
#print axioms KuramotoCore.QuarterKernel.arrow_rescale
