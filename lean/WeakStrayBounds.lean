import PhysicalStrayCost
import SchurNumeratorPerturbation

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.WeakStray

open TinyTrial Projective PhysicalDual

def quadraticField (a b : ℝ) (l : Fin 4) : ℝ :=
  a*(QuarterSupport.quarterCos l)^2+b*(QuarterSupport.quarterSin l)^2

theorem cosine_field_abs (l : Fin 4) : |QuarterSupport.quarterCos l|≤1 := by
  fin_cases l <;> norm_num [QuarterSupport.quarterCos]

theorem sine_field_abs (l : Fin 4) : |QuarterSupport.quarterSin l|≤1 := by
  fin_cases l <;> norm_num [QuarterSupport.quarterSin]

theorem quadratic_field_abs (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (ha1 : a≤1) (hb1 : b≤1) (l : Fin 4) : |quadraticField a b l|≤1 := by
  fin_cases l <;> norm_num [quadraticField,QuarterSupport.quarterCos,QuarterSupport.quarterSin]
  all_goals exact abs_le.mpr ⟨by linarith,by assumption⟩

theorem mainCoupling_quadratic {n : ℕ} (G : Graph n) (θ : Phase n)
    (B : Finset (Fin n)) (j : Fin n→Fin 4) (e : Fin n) (a b : ℝ) :
    mainCoupling G θ B j e (quadraticField a b)=
      a*mainCoupling G θ B j e (fun l=>(QuarterSupport.quarterCos l)^2)+
      b*mainCoupling G θ B j e (fun l=>(QuarterSupport.quarterSin l)^2) := by
  simp only [mainCoupling,quadraticField,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring

theorem idealCoupling_quadratic (W : Fin 4→ℝ) (φ a b : ℝ) :
    idealCoupling W φ (quadraticField a b)=
      a*Real.cos φ*(W 0-W 2)+b*Real.sin φ*(W 1-W 3) := by
  simp only [idealCoupling,Real.cos_sub,(QuarterSupport.angle_trig _).1,(QuarterSupport.angle_trig _).2]
  norm_num [Fin.sum_univ_succ,quadraticField,QuarterSupport.quarterCos,QuarterSupport.quarterSin]
  change W 0*Real.cos φ*a+(W 1*Real.sin φ*b+
    (-(W 2*Real.cos φ*a)+-(W 3*Real.sin φ*b)))=_
  ring

theorem bounded_main_sum {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (e : Fin n) (v : Phase n) (hv : ∀ a,|v a|≤1) :
    |∑ a∈B,edge G e a*v a|≤(n : ℝ) := by
  have hc : (B.card : ℝ)≤(n : ℝ) := by
    exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
  calc
    _ ≤ ∑ a∈B,|edge G e a*v a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a∈B,(1 : ℝ) := by
      apply Finset.sum_le_sum
      intro a _ha
      rw [abs_mul,abs_of_nonneg (edge_nonneg G e a)]
      simpa only [one_mul] using mul_le_mul (edge_le_one G e a) (hv a)
        (abs_nonneg _) (by norm_num : (0 : ℝ)≤1)
    _ = (B.card : ℝ) := by simp
    _ ≤ _ := hc

theorem mainCoupling_abs {n : ℕ} (G : Graph n) (θ : Phase n)
    (B : Finset (Fin n)) (j : Fin n→Fin 4) (e : Fin n) (f : Fin 4→ℝ)
    (hf : ∀ l,|f l|≤1) : |mainCoupling G θ B j e f|≤(n : ℝ) := by
  have hv (a : Fin n) : |Real.cos (θ e-θ a)*f (j a)|≤1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (Real.abs_cos_le_one _) (hf (j a))
      (abs_nonneg _) (by norm_num : (0 : ℝ)≤1)
  simpa only [mainCoupling,mul_assoc] using bounded_main_sum G B e
    (fun a=>Real.cos (θ e-θ a)*f (j a)) hv

theorem idealCoupling_abs {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (e : Fin n) (φ : ℝ) (f : Fin 4→ℝ)
    (hf : ∀ l,|f l|≤1) : |idealCoupling (mainWeight G B j e) φ f|≤(n : ℝ) := by
  have hid : idealCoupling (mainWeight G B j e) φ f=
      ∑ a∈B,edge G e a*(Real.cos (φ-QuarterSupport.angle (j a))*f (j a)) := by
    simpa only [idealCoupling,mul_assoc] using sum_mainWeight_mul G B j e
      (fun l=>Real.cos (φ-QuarterSupport.angle l)*f l)
  rw [hid]
  apply bounded_main_sum
  intro a
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul (Real.abs_cos_le_one _) (hf (j a))
    (abs_nonneg _) (by norm_num : (0 : ℝ)≤1)

theorem rowField_abs {n : ℕ} (G : Graph n) (θ : Phase n) (e : Fin n) :
    |rowField G θ e|≤(n : ℝ) := by
  simpa only [rowField] using bounded_main_sum G Finset.univ e
    (fun a=>Real.cos (θ e-θ a)) (fun a=>Real.abs_cos_le_one _)

theorem outside_card_le {n : ℕ} (B : Finset (Fin n)) :
    ((outside B).card : ℝ)≤(n : ℝ) := by
  exact_mod_cast (show (outside B).card≤n by simpa using Finset.card_le_univ (outside B))

theorem actual_denominator_bounds {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (hB : (outside B).Nonempty)
    (e : Fin n) :
    0<rowField G θ e+((outside B).card : ℝ) ∧
      rowField G θ e+((outside B).card : ℝ)≤2*(n : ℝ) := by
  have hb : (0 : ℝ)<((outside B).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
  have hh := localMinimum_rowField_nonneg G h e
  have hu := (abs_le.mp (rowField_abs G θ e)).2
  have hc := outside_card_le B
  constructor <;> linarith

end KuramotoCore.Round12.WeakStray

end

#print axioms KuramotoCore.Round12.WeakStray.idealCoupling_quadratic
#print axioms KuramotoCore.Round12.WeakStray.actual_denominator_bounds
