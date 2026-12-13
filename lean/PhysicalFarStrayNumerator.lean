import PhysicalFarStrayCost
import FarStraySign

open scoped BigOperators

namespace KuramotoCore.Round12.WeakStray

open TinyTrial PhysicalDual

theorem mainWeight_total_le {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (e : Fin n) : (∑ l,mainWeight G B j e l)≤(n : ℝ) := by
  rw [sum_mainWeight]
  have hc : (B.card : ℝ)≤(n : ℝ) := by
    exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
  calc
    _ ≤ ∑ i∈B,(1 : ℝ) := Finset.sum_le_sum (fun i _=>edge_le_one G e i)
    _ = (B.card : ℝ) := by simp
    _ ≤ _ := hc

/-- All normalized row constraints are derived from one actual graph row.
The compatible parent capacities and effective degree floor remain explicit. -/
theorem localMinimum_ideal_far_numerator {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (α : ℝ)
    (B : Finset (Fin n)) (j : Fin n→Fin 4) (m : Fin n→ℤ) (t : Phase n)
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
    (e : Fin n) (he : e∈outside B)
    (hex : s≤Real.cos (θ e-α)^2) (hey : s≤Real.sin (θ e-α)^2) :
    idealCoupling (mainWeight G B j e) (θ e-α) (fun _=>1)*
        idealCoupling (mainWeight G B j e) (θ e-α) (quadraticField a b)-
      a*(idealCoupling (mainWeight G B j e) (θ e-α) QuarterSupport.quarterCos)^2-
      b*(idealCoupling (mainWeight G B j e) (θ e-α) QuarterSupport.quarterSin)^2≤
        -(η*s^2/512)*(n : ℝ)^2 := by
  let W := mainWeight G B j e
  let A := (W 0+W 2)/(n : ℝ)
  let B0 := (W 1+W 3)/(n : ℝ)
  let d0 := (W 0-W 2)/(n : ℝ)
  let d1 := (W 1-W 3)/(n : ℝ)
  let δ := ((∑ i∈B,|t i|)+((outside B).card : ℝ))/(n : ℝ)
  let x := Real.cos (θ e-α)
  let y := Real.sin (θ e-α)
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hne : (n : ℝ)≠0 := ne_of_gt hnR
  have hw (l : Fin 4) : 0≤W l := mainWeight_nonneg G B j e l
  have htotal := mainWeight_total_le G B j e
  norm_num [Fin.sum_univ_succ] at htotal
  change W 0+(W 1+(W 2+W 3))≤(n : ℝ) at htotal
  have hA : 0≤A ∧ A≤1 := ⟨div_nonneg (add_nonneg (hw 0) (hw 2)) hnR.le,
    (div_le_iff₀ hnR).2 (by nlinarith only [htotal,hw 1,hw 3])⟩
  have hB0 : 0≤B0 ∧ B0≤1 := ⟨div_nonneg (add_nonneg (hw 1) (hw 3)) hnR.le,
    (div_le_iff₀ hnR).2 (by nlinarith only [htotal,hw 0,hw 2])⟩
  have hrect := mainWeight_rectangles G B j e (E*(n : ℝ)) (O*(n : ℝ)) h0 h2 h1 h3
  have hdu : |d0|≤A := by
    dsimp only [d0,A]
    rw [abs_div,abs_of_pos hnR]
    exact div_le_div_of_nonneg_right hrect.1.2.1 hnR.le
  have hdv : |d1|≤B0 := by
    dsimp only [d1,B0]
    rw [abs_div,abs_of_pos hnR]
    exact div_le_div_of_nonneg_right hrect.2.2.1 hnR.le
  have hcapA : A+|d0|≤2*E := by
    dsimp only [A,d0]
    rw [abs_div,abs_of_pos hnR,← add_div]
    apply (div_le_iff₀ hnR).2
    nlinarith only [hrect.1.2.2]
  have hcapB : B0+|d1|≤2*O := by
    dsimp only [B0,d1]
    rw [abs_div,abs_of_pos hnR,← add_div]
    apply (div_le_iff₀ hnR).2
    nlinarith only [hrect.2.2.2]
  have heB : e∉B := by simpa [outside] using he
  have hdeg := stray_main_degree_closed G B j e heB
  norm_num [Fin.sum_univ_succ] at hdeg
  change (G.degree e : ℝ)+1≤W 0+(W 1+(W 2+W 3))+((outside B).card : ℝ) at hdeg
  have hAB : μ≤A+B0 := by
    dsimp only [A,B0]
    rw [← add_div]
    apply (le_div_iff₀ hnR).2
    nlinarith only [hdeg,hdegree e]
  have htorque : |y*d0-x*d1|≤δ := by
    have hh := localMinimum_main_torque_bound G h α B j m t hθ e
    have hdiv := div_le_div_of_nonneg_right hh hnR.le
    dsimp only [x,y,d0,d1,δ]
    rw [show Real.sin (θ e-α)*((W 0-W 2)/(n : ℝ))-
      Real.cos (θ e-α)*((W 1-W 3)/(n : ℝ))=
      (Real.sin (θ e-α)*(W 0-W 2)-Real.cos (θ e-α)*(W 1-W 3))/(n : ℝ) by ring,
      abs_div,abs_of_pos hnR]
    exact hdiv
  have hδ : 0≤δ := div_nonneg
    (add_nonneg (Finset.sum_nonneg (fun i _=>abs_nonneg (t i))) (Nat.cast_nonneg _)) hnR.le
  have hxy : x^2+y^2=1 := by nlinarith only [Real.sin_sq_add_cos_sq (θ e-α)]
  have hneg := IdealStar.far_stray_numerator_negative μ E O x y d0 d1 A B0 a b η s δ
    hE hO hd hxy hA hB0 hdu hdv hcapA hcapB hμ hAB ha hb hη hη1 hs hs1
    hex hey hδ htorque hsmall hfirst hsecond
  have hmul := mul_le_mul_of_nonneg_right hneg (sq_nonneg (n : ℝ))
  convert hmul using 1
  · rw [idealCoupling_one,idealCoupling_quadratic,idealCoupling_cos,idealCoupling_sin]
    dsimp only [W,x,y,d0,d1,A,B0]
    field_simp
    ring
  · ring

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.localMinimum_ideal_far_numerator
