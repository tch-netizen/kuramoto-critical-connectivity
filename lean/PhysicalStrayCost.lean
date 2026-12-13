import PhysicalStraySchur

open scoped BigOperators

namespace KuramotoCore.Round12.WeakStray

open TinyTrial Projective PhysicalDual

theorem quarter_zeroExtension_boundary {n : ℕ} (G : Graph n) (θ : Phase n)
    (B : Finset (Fin n)) (j : Fin n → Fin 4) (f : Fin 4 → ℝ) :
    hessianForm G θ (zeroExtension B (fun a=>f (j a)))=
      restrictedQuadratic G θ B (fun a=>f (j a))+
        ∑ e∈outside B,mainCoupling G θ B j e (fun l=>(f l)^2) := by
  classical
  rw [hessian_zeroExtension]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  unfold mainCoupling
  apply Finset.sum_congr rfl
  intro a ha
  have heB : e∉B := by simpa [outside] using he
  have hae : a≠e := by intro h; subst a; exact heB ha
  rw [closedEdge_eq_diag_add,if_neg hae,zero_add,edge_symm G a e,
    show θ a-θ e= -(θ e-θ a) by ring,Real.cos_neg]

/-- Exceptional vertices retain their complete boundary diagonal and their
regularized Schur gain. No unsigned main-boundary error is substituted. -/
theorem localMinimum_main_plus_stray_cost {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (hB : (outside B).Nonempty)
    (j : Fin n → Fin 4) (f : Fin 4 → ℝ) :
    0≤restrictedQuadratic G θ B (fun a=>f (j a))+
      ∑ e∈outside B,(mainCoupling G θ B j e (fun l=>(f l)^2)-
        (mainCoupling G θ B j e f)^2/(rowField G θ e+((outside B).card : ℝ))) := by
  have hs := localMinimum_quarter_stray_schur G h B hB j f
  rw [quarter_zeroExtension_boundary] at hs
  rw [Finset.sum_sub_distrib]
  linarith only [hs]

theorem localMinimum_weighted_main_plus_stray_cost {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (hB : (outside B).Nonempty)
    (j : Fin n → Fin 4) (f g : Fin 4 → ℝ) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    0≤a*restrictedQuadratic G θ B (fun i=>f (j i))+
      b*restrictedQuadratic G θ B (fun i=>g (j i))+
      ∑ e∈outside B,(a*mainCoupling G θ B j e (fun l=>(f l)^2)+
        b*mainCoupling G θ B j e (fun l=>(g l)^2)-
        (a*(mainCoupling G θ B j e f)^2+b*(mainCoupling G θ B j e g)^2)/
          (rowField G θ e+((outside B).card : ℝ))) := by
  have h1 := mul_nonneg ha (localMinimum_main_plus_stray_cost G h B hB j f)
  have h2 := mul_nonneg hb (localMinimum_main_plus_stray_cost G h B hB j g)
  have hh := add_nonneg h1 h2
  convert hh using 1
  simp only [mul_add,mul_sub,mul_div_assoc,add_div,Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.localMinimum_main_plus_stray_cost
#print axioms KuramotoCore.Round12.WeakStray.localMinimum_weighted_main_plus_stray_cost
