import WeakStrayBounds

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.WeakStray

open TinyTrial PhysicalDual

def quarterStrayCost {n : ℕ} (G : Graph n) (θ : Phase n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (a b : ℝ) (e : Fin n) : ℝ :=
  rowCost a b (mainCoupling G θ B j e (quadraticField a b))
    (mainCoupling G θ B j e QuarterSupport.quarterCos)
    (mainCoupling G θ B j e QuarterSupport.quarterSin)
    (rowField G θ e+((outside B).card : ℝ))

/-- The finite graph row inherits a uniform negative cost from an ideal
numerator gap. The error is 7U+2b and does not divide by the main variance,
the ideal radial field, or the exceptional mass. -/
theorem localMinimum_far_stray_cost {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (B : Finset (Fin n)) (hB : (outside B).Nonempty)
    (j : Fin n→Fin 4) (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (a b margin : ℝ) (ha : 0≤a) (hb : 0≤b) (ha1 : a≤1) (hb1 : b≤1)
    (hm : 0≤margin) (e : Fin n)
    (hideal :
      idealCoupling (mainWeight G B j e) (θ e-α) (fun _=>1)*
          idealCoupling (mainWeight G B j e) (θ e-α) (quadraticField a b)-
        a*(idealCoupling (mainWeight G B j e) (θ e-α) QuarterSupport.quarterCos)^2-
        b*(idealCoupling (mainWeight G B j e) (θ e-α) QuarterSupport.quarterSin)^2≤
          -margin*(n : ℝ)^2)
    (herr : 7*(∑ i∈B,|t i|)+2*((outside B).card : ℝ)≤margin*(n : ℝ)/2) :
    quarterStrayCost G θ B j a b e≤-margin*(n : ℝ)/4 := by
  let U := ∑ i∈B,|t i|
  let β := ((outside B).card : ℝ)
  let C := mainCoupling G θ B j e (quadraticField a b)
  let C0 := idealCoupling (mainWeight G B j e) (θ e-α) (quadraticField a b)
  let X := mainCoupling G θ B j e QuarterSupport.quarterCos
  let X0 := idealCoupling (mainWeight G B j e) (θ e-α) QuarterSupport.quarterCos
  let Y := mainCoupling G θ B j e QuarterSupport.quarterSin
  let Y0 := idealCoupling (mainWeight G B j e) (θ e-α) QuarterSupport.quarterSin
  let R := idealCoupling (mainWeight G B j e) (θ e-α) (fun _=>1)
  let d := rowField G θ e+β
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hU : 0≤U := Finset.sum_nonneg (fun i _=>abs_nonneg (t i))
  have hβ : 0≤β := Nat.cast_nonneg _
  have hquad := quadratic_field_abs a b ha hb ha1 hb1
  have hC0 : |C0|≤(n : ℝ) := idealCoupling_abs G B j e (θ e-α) _ hquad
  have hC : |C-C0|≤U := by
    simpa only [one_mul] using mainCoupling_error G θ α B j m t hθ e _ 1 (by norm_num) hquad
  have hX : |X|≤(n : ℝ) := mainCoupling_abs G θ B j e _ cosine_field_abs
  have hX0 : |X0|≤(n : ℝ) := idealCoupling_abs G B j e (θ e-α) _ cosine_field_abs
  have hY : |Y|≤(n : ℝ) := mainCoupling_abs G θ B j e _ sine_field_abs
  have hY0 : |Y0|≤(n : ℝ) := idealCoupling_abs G B j e (θ e-α) _ sine_field_abs
  have hXX : |X-X0|≤U := by
    simpa only [one_mul] using mainCoupling_error G θ α B j m t hθ e _ 1 (by norm_num) cosine_field_abs
  have hYY : |Y-Y0|≤U := by
    simpa only [one_mul] using mainCoupling_error G θ α B j m t hθ e _ 1 (by norm_num) sine_field_abs
  have hfield : |rowField G θ e-R|≤U+β := by
    simpa only [R,idealCoupling_one] using rowField_error G θ α B j m t hθ e
  have hdR : |d-R|≤U+2*β := by
    have hh := abs_add (rowField G θ e-R) β
    rw [abs_of_nonneg hβ] at hh
    dsimp only [d]
    rw [show rowField G θ e+β-R=(rowField G θ e-R)+β by ring]
    linarith only [hh,hfield]
  have hd := actual_denominator_bounds G h B hB e
  have hbudget : (2*(n : ℝ))*U+(n : ℝ)*(U+2*β)+2*(n : ℝ)*(a+b)*U≤
      (margin*(n : ℝ)^2)/2 := by
    have hab : a+b≤2 := by linarith only [ha1,hb1]
    have hmul := mul_le_mul_of_nonneg_right hab (mul_nonneg hnR.le hU)
    have hlast := mul_le_mul_of_nonneg_left herr hnR.le
    change (n : ℝ)*(7*U+2*β)≤(n : ℝ)*(margin*(n : ℝ)/2) at hlast
    nlinarith only [hmul,hlast]
  have hmargin : 0≤margin*(n : ℝ)^2 := mul_nonneg hm (sq_nonneg _)
  have hh := perturbed_negative_cost a b C C0 X X0 Y Y0 d R (2*(n : ℝ))
    (n : ℝ) (n : ℝ) U (U+2*β) U (margin*(n : ℝ)^2)
    ha hb hd.1 hd.2 hnR.le hnR.le hU (by positivity) hU hC0 hC hdR
    hX hX0 hY hY0 hXX hYY hmargin (by simpa only [neg_mul] using hideal) hbudget
  change quarterStrayCost G θ B j a b e≤_ at hh
  have hid : -(margin*(n : ℝ)^2/2)/(2*(n : ℝ))= -margin*(n : ℝ)/4 := by
    field_simp
    ring
  rw [hid] at hh
  exact hh

theorem localMinimum_main_pays_far_strays {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (B : Finset (Fin n)) (hB : (outside B).Nonempty)
    (j : Fin n→Fin 4) (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (a b margin : ℝ) (ha : 0≤a) (hb : 0≤b) (ha1 : a≤1) (hb1 : b≤1)
    (hm : 0≤margin)
    (hideal : ∀ e∈outside B,
      idealCoupling (mainWeight G B j e) (θ e-α) (fun _=>1)*
          idealCoupling (mainWeight G B j e) (θ e-α) (quadraticField a b)-
        a*(idealCoupling (mainWeight G B j e) (θ e-α) QuarterSupport.quarterCos)^2-
        b*(idealCoupling (mainWeight G B j e) (θ e-α) QuarterSupport.quarterSin)^2≤
          -margin*(n : ℝ)^2)
    (herr : 7*(∑ i∈B,|t i|)+2*((outside B).card : ℝ)≤margin*(n : ℝ)/2) :
    margin*(n : ℝ)*((outside B).card : ℝ)/4≤
      a*restrictedQuadratic G θ B (fun i=>QuarterSupport.quarterCos (j i))+
      b*restrictedQuadratic G θ B (fun i=>QuarterSupport.quarterSin (j i)) := by
  have hrows : (∑ e∈outside B,quarterStrayCost G θ B j a b e)≤
      -margin*(n : ℝ)*((outside B).card : ℝ)/4 := by
    have hh := Finset.sum_le_sum (s:=outside B) (fun e he=>
      localMinimum_far_stray_cost hn G h α B hB j m t hθ a b margin ha hb ha1 hb1 hm e (hideal e he) herr)
    simp only [Finset.sum_const,nsmul_eq_mul] at hh
    convert hh using 1
    ring
  have hsoft := localMinimum_weighted_main_plus_stray_cost G h B hB j
    QuarterSupport.quarterCos QuarterSupport.quarterSin a b ha hb
  have hid : (∑ e∈outside B,quarterStrayCost G θ B j a b e)=
      ∑ e∈outside B,(a*mainCoupling G θ B j e (fun l=>(QuarterSupport.quarterCos l)^2)+
        b*mainCoupling G θ B j e (fun l=>(QuarterSupport.quarterSin l)^2)-
        (a*(mainCoupling G θ B j e QuarterSupport.quarterCos)^2+
          b*(mainCoupling G θ B j e QuarterSupport.quarterSin)^2)/
          (rowField G θ e+((outside B).card : ℝ))) := by
    apply Finset.sum_congr rfl
    intro e _he
    unfold quarterStrayCost rowCost
    rw [mainCoupling_quadratic]
    ring
  rw [← hid] at hsoft
  linarith only [hrows,hsoft]

end KuramotoCore.Round12.WeakStray

end

#print axioms KuramotoCore.Round12.WeakStray.localMinimum_far_stray_cost
#print axioms KuramotoCore.Round12.WeakStray.localMinimum_main_pays_far_strays
