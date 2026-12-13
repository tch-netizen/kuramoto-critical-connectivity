import MixedStrayBounds

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray
open TinyTrial PhysicalDual

noncomputable def mixedStrayCost {n : ℕ} (G : Graph n) (θ : Phase n)
    (B : Finset (Fin n)) (f g : Phase n) (a b : ℝ) (e : Fin n) : ℝ :=
  rowCost a b
    (a*mainRowPairing G θ B e (fun i=>(f i)^2)+b*mainRowPairing G θ B e (fun i=>(g i)^2))
    (mainRowPairing G θ B e f) (mainRowPairing G θ B e g)
    (rowField G θ e+((outside B).card : ℝ))

theorem localMinimum_mixed_main_plus_stray_cost {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (hB : (outside B).Nonempty)
    (f g : Phase n) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    0≤a*restrictedQuadratic G θ B f+b*restrictedQuadratic G θ B g+
      ∑ e∈outside B,mixedStrayCost G θ B f g a b e := by
  have h1 := mul_nonneg ha (localMinimum_general_main_stray_cost G h B hB f)
  have h2 := mul_nonneg hb (localMinimum_general_main_stray_cost G h B hB g)
  have hh := add_nonneg h1 h2
  convert hh using 1
  simp only [mixedStrayCost,rowCost,mul_add,mul_sub,mul_div_assoc,Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

/-- The same signed stray margin survives two simultaneous main trial
corrections controlled by the main L¹ offset. Work before division removes
any need for a lower bound on the individual radial fields. -/
theorem localMinimum_mixed_far_row {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (α : ℝ)
    (B : Finset (Fin n)) (hB : (outside B).Nonempty)
    (j : Fin n→Fin 4) (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (μ E O a b η s : ℝ) (hE : 0<E) (hO : 0<O) (hd : 0<μ-E-O)
    (h0 : ((group B j 0).card : ℝ)≤E*(n : ℝ))
    (h2 : ((group B j 2).card : ℝ)≤E*(n : ℝ))
    (h1 : ((group B j 1).card : ℝ)≤O*(n : ℝ))
    (h3 : ((group B j 3).card : ℝ)≤O*(n : ℝ))
    (hμ : 1/2≤μ) (hdegree : ∀ e,μ*(n : ℝ)+((outside B).card : ℝ)≤(G.degree e : ℝ)+1)
    (ha : 1/4≤a ∧ a≤1) (hb : 1/4≤b ∧ b≤1)
    (hη : 0<η) (hη1 : η≤1) (hs : 0<s) (hs1 : s≤1)
    (hsmall : ((∑ i∈B,|t i|)+((outside B).card : ℝ))/(n : ℝ)≤η*s^3/10000000)
    (hfirst : (a+b+η)*E^2≤4*b*O*(μ-E-O))
    (hsecond : (a+b+η)*O^2≤4*a*E*(μ-E-O))
    (hfar : ∀ e∈outside B,s≤Real.cos (θ e-α)^2 ∧ s≤Real.sin (θ e-α)^2)
    (f g : Phase n)
    (hf : ∀ i∈B,|f i-QuarterSupport.quarterCos (j i)|≤1)
    (hg : ∀ i∈B,|g i-QuarterSupport.quarterSin (j i)|≤1)
    (hfl : (∑ i∈B,|f i-QuarterSupport.quarterCos (j i)|)≤8*(∑ i∈B,|t i|))
    (hgl : (∑ i∈B,|g i-QuarterSupport.quarterSin (j i)|)≤8*(∑ i∈B,|t i|))
    (e : Fin n) (he : e∈outside B) :
    mixedStrayCost G θ B f g a b e≤-(η*s^2/2048)*(n : ℝ) := by
  let U := ∑ i∈B,|t i|
  let β := ((outside B).card : ℝ)
  let C := a*mainRowPairing G θ B e (fun i=>(f i)^2)+b*mainRowPairing G θ B e (fun i=>(g i)^2)
  let C0 := idealCoupling (mainWeight G B j e) (θ e-α) (quadraticField a b)
  let X := mainRowPairing G θ B e f
  let X0 := idealCoupling (mainWeight G B j e) (θ e-α) QuarterSupport.quarterCos
  let Y := mainRowPairing G θ B e g
  let Y0 := idealCoupling (mainWeight G B j e) (θ e-α) QuarterSupport.quarterSin
  let R := idealCoupling (mainWeight G B j e) (θ e-α) (fun _=>1)
  let d := rowField G θ e+β
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hU : 0≤U := Finset.sum_nonneg (fun i _=>abs_nonneg (t i))
  have hβ : 0≤β := Nat.cast_nonneg _
  have ha0 : 0≤a := by linarith only [ha.1]
  have hb0 : 0≤b := by linarith only [hb.1]
  have hnum := localMinimum_ideal_far_numerator hn G h α B j m t hθ
    μ E O a b η s hE hO hd h0 h2 h1 h3 hμ hdegree ha hb hη hη1 hs hs1 hsmall
    hfirst hsecond e he (hfar e he).1 (hfar e he).2
  have hX := mixed_pairing_bounds G θ α B j m t hθ e f _ cosine_field_abs hf hfl
  have hY := mixed_pairing_bounds G θ α B j m t hθ e g _ sine_field_abs hg hgl
  have hquad := quadratic_field_abs a b ha0 hb0 ha.2 hb.2
  have hC0 : |C0|≤(n : ℝ) := idealCoupling_abs G B j e (θ e-α) _ hquad
  have hC : |C-C0|≤65*U := by
    have ht := mainCoupling_error G θ α B j m t hθ e _ 1 (by norm_num) hquad
    rw [mainCoupling_quadratic,one_mul] at ht
    exact mixed_quadratic_error a b _ _ _ _ C0 U ha0 hb0 ha.2 hb.2 hX.2.2 hY.2.2 ht
  have hX0 : |X0|≤2*(n : ℝ) :=
    (idealCoupling_abs G B j e (θ e-α) _ cosine_field_abs).trans (by linarith only [hnR])
  have hY0 : |Y0|≤2*(n : ℝ) :=
    (idealCoupling_abs G B j e (θ e-α) _ sine_field_abs).trans (by linarith only [hnR])
  have hfield : |rowField G θ e-R|≤U+β := by
    simpa only [R,idealCoupling_one] using rowField_error G θ α B j m t hθ e
  have hdR : |d-R|≤U+2*β := by
    have hh := abs_add (rowField G θ e-R) β
    rw [abs_of_nonneg hβ] at hh
    dsimp only [d]
    rw [show rowField G θ e+β-R=(rowField G θ e-R)+β by ring]
    linarith only [hh,hfield]
  have hd' := actual_denominator_bounds G h B hB e
  have hbudget := mixed_cost_budget U β (n : ℝ) η s a b hU hβ hnR hη.le hs1 ha.2 hb.2 hsmall
  have hh := perturbed_negative_cost a b C C0 X X0 Y Y0 d R (2*(n : ℝ))
    (n : ℝ) (2*(n : ℝ)) (9*U) (U+2*β) (65*U) (η*s^2/512*(n : ℝ)^2)
    ha0 hb0 hd'.1 hd'.2 hnR.le (by positivity) (by positivity) (by positivity) (by positivity)
    hC0 hC hdR hX.1 hX0 hY.1 hY0 hX.2.1 hY.2.1 (by positivity)
    (by simpa only [neg_mul] using hnum) hbudget
  change mixedStrayCost G θ B f g a b e≤_ at hh
  apply hh.trans
  apply le_of_eq
  field_simp
  ring

theorem localMinimum_mixed_compatible_far_strays {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (α : ℝ)
    (B : Finset (Fin n)) (hB : (outside B).Nonempty)
    (j : Fin n→Fin 4) (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (μ E O a b η s : ℝ) (hE : 0<E) (hO : 0<O) (hd : 0<μ-E-O)
    (h0 : ((group B j 0).card : ℝ)≤E*(n : ℝ))
    (h2 : ((group B j 2).card : ℝ)≤E*(n : ℝ))
    (h1 : ((group B j 1).card : ℝ)≤O*(n : ℝ))
    (h3 : ((group B j 3).card : ℝ)≤O*(n : ℝ))
    (hμ : 1/2≤μ) (hdegree : ∀ e,μ*(n : ℝ)+((outside B).card : ℝ)≤(G.degree e : ℝ)+1)
    (ha : 1/4≤a ∧ a≤1) (hb : 1/4≤b ∧ b≤1)
    (hη : 0<η) (hη1 : η≤1) (hs : 0<s) (hs1 : s≤1)
    (hsmall : ((∑ i∈B,|t i|)+((outside B).card : ℝ))/(n : ℝ)≤η*s^3/10000000)
    (hfirst : (a+b+η)*E^2≤4*b*O*(μ-E-O))
    (hsecond : (a+b+η)*O^2≤4*a*E*(μ-E-O))
    (hfar : ∀ e∈outside B,s≤Real.cos (θ e-α)^2 ∧ s≤Real.sin (θ e-α)^2)
    (f g : Phase n)
    (hf : ∀ i∈B,|f i-QuarterSupport.quarterCos (j i)|≤1)
    (hg : ∀ i∈B,|g i-QuarterSupport.quarterSin (j i)|≤1)
    (hfl : (∑ i∈B,|f i-QuarterSupport.quarterCos (j i)|)≤8*(∑ i∈B,|t i|))
    (hgl : (∑ i∈B,|g i-QuarterSupport.quarterSin (j i)|)≤8*(∑ i∈B,|t i|)) :
    (η*s^2/2048)*(n : ℝ)*((outside B).card : ℝ)≤
      a*restrictedQuadratic G θ B f+b*restrictedQuadratic G θ B g := by
  have hrows := Finset.sum_le_sum (s:=outside B) (fun e he=>
    localMinimum_mixed_far_row hn G h α B hB j m t hθ μ E O a b η s hE hO hd h0 h2 h1 h3
      hμ hdegree ha hb hη hη1 hs hs1 hsmall hfirst hsecond hfar f g hf hg hfl hgl e he)
  simp only [Finset.sum_const,nsmul_eq_mul] at hrows
  have hsoft := localMinimum_mixed_main_plus_stray_cost G h B hB f g a b
    (by linarith only [ha.1]) (by linarith only [hb.1])
  linarith only [hrows,hsoft]

end KuramotoCore.Round12.WeakStray
#print axioms KuramotoCore.Round12.WeakStray.localMinimum_mixed_far_row
#print axioms KuramotoCore.Round12.WeakStray.localMinimum_mixed_compatible_far_strays
