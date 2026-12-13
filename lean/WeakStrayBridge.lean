import WeakMainRestriction
import StrayTorque

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.WeakStray

open TinyTrial Projective PhysicalDual

def rowField {n : ℕ} (G : Graph n) (θ : Phase n) (e : Fin n) : ℝ :=
  ∑ a,edge G e a*Real.cos (θ e-θ a)

def mainCoupling {n : ℕ} (G : Graph n) (θ : Phase n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (e : Fin n) (f : Fin 4→ℝ) : ℝ :=
  ∑ a∈B,edge G e a*Real.cos (θ e-θ a)*f (j a)

def idealCoupling (W : Fin 4→ℝ) (φ : ℝ) (f : Fin 4→ℝ) : ℝ :=
  ∑ l,W l*Real.cos (φ-QuarterSupport.angle l)*f l

theorem opposite_weight_rectangle (u v M : ℝ)
    (hu : 0≤u) (hv : 0≤v) (huM : u≤M) (hvM : v≤M) :
    0≤|u-v| ∧ |u-v|≤u+v ∧ |u-v|+(u+v)≤2*M := by
  refine ⟨abs_nonneg _,?_,?_⟩
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · by_cases h : v≤u
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [huM]
    · rw [abs_of_nonpos (by linarith only [h])]
      linarith only [hvM]

theorem mainWeight_rectangles {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (e : Fin n) (E O : ℝ)
    (h0 : ((group B j 0).card : ℝ)≤E) (h2 : ((group B j 2).card : ℝ)≤E)
    (h1 : ((group B j 1).card : ℝ)≤O) (h3 : ((group B j 3).card : ℝ)≤O) :
    (0≤|mainWeight G B j e 0-mainWeight G B j e 2| ∧
      |mainWeight G B j e 0-mainWeight G B j e 2|≤mainWeight G B j e 0+mainWeight G B j e 2 ∧
      |mainWeight G B j e 0-mainWeight G B j e 2|+
        (mainWeight G B j e 0+mainWeight G B j e 2)≤2*E) ∧
    (0≤|mainWeight G B j e 1-mainWeight G B j e 3| ∧
      |mainWeight G B j e 1-mainWeight G B j e 3|≤mainWeight G B j e 1+mainWeight G B j e 3 ∧
      |mainWeight G B j e 1-mainWeight G B j e 3|+
        (mainWeight G B j e 1+mainWeight G B j e 3)≤2*O) := by
  exact ⟨opposite_weight_rectangle _ _ E (mainWeight_nonneg G B j e 0) (mainWeight_nonneg G B j e 2)
      ((mainWeight_le_group_card G B j e 0).trans h0) ((mainWeight_le_group_card G B j e 2).trans h2),
    opposite_weight_rectangle _ _ O (mainWeight_nonneg G B j e 1) (mainWeight_nonneg G B j e 3)
      ((mainWeight_le_group_card G B j e 1).trans h1) ((mainWeight_le_group_card G B j e 3).trans h3)⟩

/-- A genuine stray loses exactly the removed closed mass; there is no extra
1/n defect in passing from the closed-degree floor to the main row. -/
theorem stray_main_degree_closed {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (j : Fin n→Fin 4) (e : Fin n) (he : e∉B) :
    (G.degree e : ℝ)+1-((outside B).card : ℝ)≤∑ l,mainWeight G B j e l := by
  rw [sum_mainWeight]
  have hh := restricted_closed_degree G B e
  have hid : (∑ a∈B,closedEdge G e a)=∑ a∈B,edge G e a := by
    apply Finset.sum_congr rfl
    intro a ha
    have hne : e≠a := by intro h;subst a;exact he ha
    simp only [closedEdge,hne,if_false]
  rw [hid] at hh
  exact hh

theorem main_cos_error {n : ℕ} (θ : Phase n) (α : ℝ) (j : Fin n→Fin 4)
    (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+t a+(2*Real.pi)*(m a : ℝ))
    (e a : Fin n) :
    |Real.cos (θ e-θ a)-Real.cos (θ e-α-QuarterSupport.angle (j a))|≤|t a| := by
  rw [phase_cos_main θ α j m t hθ e a]
  have hh := QuarterOffsets.cos_difference_le
    (θ e-α-QuarterSupport.angle (j a)-t a) (θ e-α-QuarterSupport.angle (j a))
  simpa only [show θ e-α-QuarterSupport.angle (j a)-t a-
    (θ e-α-QuarterSupport.angle (j a))= -t a by ring,abs_neg] using hh

theorem mainCoupling_error {n : ℕ} (G : Graph n) (θ : Phase n) (α : ℝ)
    (B : Finset (Fin n)) (j : Fin n→Fin 4) (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+t a+(2*Real.pi)*(m a : ℝ))
    (e : Fin n) (f : Fin 4→ℝ) (F : ℝ) (_hF : 0≤F) (hf : ∀ l,|f l|≤F) :
    |mainCoupling G θ B j e f-idealCoupling (mainWeight G B j e) (θ e-α) f|≤
      F*(∑ a∈B,|t a|) := by
  have hid : idealCoupling (mainWeight G B j e) (θ e-α) f=
      ∑ a∈B,edge G e a*Real.cos (θ e-α-QuarterSupport.angle (j a))*f (j a) := by
    have hh := sum_mainWeight_mul G B j e
      (fun l=>Real.cos (θ e-α-QuarterSupport.angle l)*f l)
    simpa only [idealCoupling,mul_assoc] using hh
  rw [hid]
  unfold mainCoupling
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a∈B,|edge G e a*Real.cos (θ e-θ a)*f (j a)-
        edge G e a*Real.cos (θ e-α-QuarterSupport.angle (j a))*f (j a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a∈B,F*|t a| := by
      apply Finset.sum_le_sum
      intro a _ha
      have hid' : edge G e a*Real.cos (θ e-θ a)*f (j a)-
          edge G e a*Real.cos (θ e-α-QuarterSupport.angle (j a))*f (j a)=
          edge G e a*(Real.cos (θ e-θ a)-Real.cos (θ e-α-QuarterSupport.angle (j a)))*f (j a) := by ring
      rw [hid',abs_mul,abs_mul,abs_of_nonneg (edge_nonneg G e a)]
      have hh := mul_le_mul (edge_le_one G e a) (main_cos_error θ α j m t hθ e a)
        (abs_nonneg _) (by norm_num : (0 : ℝ)≤1)
      simp only [one_mul] at hh
      have hh' := mul_le_mul hh (hf (j a)) (abs_nonneg _) (abs_nonneg (t a))
      simpa only [one_mul,mul_comm] using hh'
    _ = _ := by rw [Finset.mul_sum]

theorem idealCoupling_cos (W : Fin 4→ℝ) (φ : ℝ) :
    idealCoupling W φ QuarterSupport.quarterCos=Real.cos φ*(W 0+W 2) := by
  simp only [idealCoupling,Real.cos_sub,(QuarterSupport.angle_trig _).1,(QuarterSupport.angle_trig _).2]
  norm_num [Fin.sum_univ_succ,QuarterSupport.quarterCos,QuarterSupport.quarterSin]
  ring

theorem idealCoupling_sin (W : Fin 4→ℝ) (φ : ℝ) :
    idealCoupling W φ QuarterSupport.quarterSin=Real.sin φ*(W 1+W 3) := by
  simp only [idealCoupling,Real.cos_sub,(QuarterSupport.angle_trig _).1,(QuarterSupport.angle_trig _).2]
  norm_num [Fin.sum_univ_succ,QuarterSupport.quarterCos,QuarterSupport.quarterSin]
  change W 1*Real.sin φ+W 3*Real.sin φ=Real.sin φ*(W 1+W 3)
  ring

theorem idealCoupling_one (W : Fin 4→ℝ) (φ : ℝ) :
    idealCoupling W φ (fun _=>1)=Real.cos φ*(W 0-W 2)+Real.sin φ*(W 1-W 3) := by
  simp only [idealCoupling,Real.cos_sub,(QuarterSupport.angle_trig _).1,(QuarterSupport.angle_trig _).2]
  norm_num [Fin.sum_univ_succ,QuarterSupport.quarterCos,QuarterSupport.quarterSin]
  change W 0*Real.cos φ+(W 1*Real.sin φ+(-(W 2*Real.cos φ)+-(W 3*Real.sin φ)))=_
  ring

theorem rowField_error {n : ℕ} (G : Graph n) (θ : Phase n) (α : ℝ)
    (B : Finset (Fin n)) (j : Fin n→Fin 4) (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+t a+(2*Real.pi)*(m a : ℝ)) (e : Fin n) :
    |rowField G θ e-(Real.cos (θ e-α)*(mainWeight G B j e 0-mainWeight G B j e 2)+
      Real.sin (θ e-α)*(mainWeight G B j e 1-mainWeight G B j e 3))|≤
      (∑ a∈B,|t a|)+((outside B).card : ℝ) := by
  have hm := mainCoupling_error G θ α B j m t hθ e (fun _=>1) 1 (by norm_num) (by intro l;norm_num)
  rw [idealCoupling_one] at hm
  simp only [mainCoupling,mul_one,one_mul] at hm
  have hs := sum_main_add_outside B (fun a=>edge G e a*Real.cos (θ e-θ a))
  have hb : |∑ a∈outside B,edge G e a*Real.cos (θ e-θ a)|≤((outside B).card : ℝ) := by
    calc
      _ ≤ ∑ a∈outside B,|edge G e a*Real.cos (θ e-θ a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a∈outside B,(1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a _ha
        rw [abs_mul,abs_of_nonneg (edge_nonneg G e a)]
        simpa only [one_mul] using mul_le_mul (edge_le_one G e a) (Real.abs_cos_le_one _)
          (abs_nonneg _) (by norm_num : (0 : ℝ)≤1)
      _ = _ := by simp
  unfold rowField
  rw [← hs]
  have hr := abs_add
    ((∑ a∈B,edge G e a*Real.cos (θ e-θ a))-
      (Real.cos (θ e-α)*(mainWeight G B j e 0-mainWeight G B j e 2)+
      Real.sin (θ e-α)*(mainWeight G B j e 1-mainWeight G B j e 3)))
    (∑ a∈outside B,edge G e a*Real.cos (θ e-θ a))
  convert hr.trans (add_le_add hm hb) using 1
  congr 1
  ring

end KuramotoCore.Round12.WeakStray

end

#print axioms KuramotoCore.Round12.WeakStray.stray_main_degree_closed
#print axioms KuramotoCore.Round12.WeakStray.mainCoupling_error
#print axioms KuramotoCore.Round12.WeakStray.rowField_error
