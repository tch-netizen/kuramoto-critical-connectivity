import PhysicalFarStrayActual
import PhysicalStrayGeneral

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray

open TinyTrial PhysicalDual

theorem mixed_pairing_bounds {n : ℕ} (G : Graph n) (θ : Phase n) (α : ℝ)
    (B : Finset (Fin n)) (j : Fin n→Fin 4) (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (e : Fin n) (v : Phase n) (p : Fin 4→ℝ) (hp : ∀ l,|p l|≤1)
    (hv : ∀ i∈B,|v i-p (j i)|≤1)
    (hl : (∑ i∈B,|v i-p (j i)|)≤8*(∑ i∈B,|t i|)) :
    |mainRowPairing G θ B e v|≤2*(n : ℝ) ∧
    |mainRowPairing G θ B e v-idealCoupling (mainWeight G B j e) (θ e-α) p|≤
      9*(∑ i∈B,|t i|) ∧
    |mainRowPairing G θ B e (fun i=>(v i)^2)-mainCoupling G θ B j e (fun l=>(p l)^2)|≤
      32*(∑ i∈B,|t i|) := by
  have hpp : |mainRowPairing G θ B e v-mainCoupling G θ B j e p|≤∑ i∈B,|v i-p (j i)| :=
    mainRowPairing_perturbation G θ B e v (fun i=>p (j i))
  have hav (i : Fin n) (hi : i∈B) : |v i|≤2 := by
    have hh := abs_add (v i-p (j i)) (p (j i))
    rw [sub_add_cancel] at hh
    linarith only [hh,hv i hi,hp (j i)]
  refine ⟨?_,?_,?_⟩
  · have hn : (B.card : ℝ)≤(n : ℝ) := by
      exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
    have hsum : (∑ i∈B,|v i-p (j i)|)≤(B.card : ℝ) := by
      simpa using Finset.sum_le_sum hv
    have hh := abs_add (mainRowPairing G θ B e v-mainCoupling G θ B j e p)
      (mainCoupling G θ B j e p)
    rw [sub_add_cancel] at hh
    linarith only [hh,hpp,hsum,hn,mainCoupling_abs G θ B j e p hp]
  · have hh := abs_sub_le (mainRowPairing G θ B e v) (mainCoupling G θ B j e p)
      (idealCoupling (mainWeight G B j e) (θ e-α) p)
    have hh' := mainCoupling_error G θ α B j m t hθ e p 1 (by norm_num) hp
    linarith only [hh,hpp,hl,hh']
  · apply (mainRowPairing_perturbation G θ B e (fun i=>(v i)^2)
      (fun i=>(p (j i))^2)).trans
    calc
      _ ≤ ∑ i∈B,4*|v i-p (j i)| := by
        apply Finset.sum_le_sum
        intro i hi
        have h2 : |p (j i)|≤2 := by linarith only [hp (j i)]
        exact (square_difference_bound (v i) (p (j i)) 2 |v i-p (j i)| (by norm_num)
          (abs_nonneg _) (hav i hi) h2 le_rfl).trans (by norm_num)
      _ ≤ _ := by rw [← Finset.mul_sum]; linarith only [hl]

theorem mixed_quadratic_error (a b x y x0 y0 c U : ℝ)
    (ha : 0≤a) (hb : 0≤b) (ha1 : a≤1) (hb1 : b≤1)
    (hx : |x-x0|≤32*U) (hy : |y-y0|≤32*U)
    (hc : |a*x0+b*y0-c|≤U) : |a*x+b*y-c|≤65*U := by
  have hu := (abs_nonneg _).trans hc
  have hax := mul_le_mul_of_nonneg_left hx ha
  have hby := mul_le_mul_of_nonneg_left hy hb
  have hx' : |a*(x-x0)|≤32*U := by
    rw [abs_mul,abs_of_nonneg ha]
    exact hax.trans (mul_le_of_le_one_left (by positivity) ha1)
  have hy' : |b*(y-y0)|≤32*U := by
    rw [abs_mul,abs_of_nonneg hb]
    exact hby.trans (mul_le_of_le_one_left (by positivity) hb1)
  rw [show a*x+b*y-c=a*(x-x0)+b*(y-y0)+(a*x0+b*y0-c) by ring]
  exact (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add hx' hy')) hc
    |>.trans (by linarith))

theorem mixed_cost_budget (U β N η s a b : ℝ)
    (hU : 0≤U) (hβ : 0≤β) (hN : 0<N) (hη : 0≤η) (hs1 : s≤1)
    (ha1 : a≤1) (hb1 : b≤1) (hsmall : (U+β)/N≤η*s^3/10000000) :
    (2*N)*(65*U)+N*(U+2*β)+2*(2*N)*(a+b)*(9*U)≤(η*s^2/512*N^2)/2 := by
  have hss : s^3≤s^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs1) (sq_nonneg s)]
  have hscale := mul_le_mul_of_nonneg_left hss (mul_nonneg hη hN.le)
  have hh := (div_le_iff₀ hN).mp hsmall
  have hb : 203*U+2*β≤(η*s^2/512)*N/2 := by
    nlinarith only [hU,hβ,hscale,hh]
  have hab : a+b≤2 := by linarith only [ha1,hb1]
  have hmul := mul_le_mul_of_nonneg_right hab (mul_nonneg hN.le hU)
  have hlast := mul_le_mul_of_nonneg_left hb hN.le
  nlinarith only [hmul,hlast]

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.mixed_pairing_bounds
#print axioms KuramotoCore.Round12.WeakStray.mixed_quadratic_error
#print axioms KuramotoCore.Round12.WeakStray.mixed_cost_budget
