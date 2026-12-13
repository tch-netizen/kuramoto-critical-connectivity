import WeakMassOpposite
import WeakMassTrim
import WeakStrayBounds

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray
open TinyTrial PhysicalDual

theorem weak_sum_bound {n : ℕ} (B : Finset (Fin n)) (f : Phase n) (d : ℝ)
    (hd : 0≤d) (hf : ∀ i∈B,f i≤d) : (∑ i∈B,f i)≤d*(n:ℝ) := by
  have hb : (B.card:ℝ)≤n := by
    exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
  calc
    _ ≤ ∑ _i∈B,d := Finset.sum_le_sum hf
    _ = d*(B.card:ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hd

theorem weak_quadratic_lower {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n))
    (v : Phase n) (hv : ∀ i,|v i|≤1) :
    -((outside B).card:ℝ)*(n:ℝ)≤restrictedQuadratic G θ B v := by
  have hbound := weak_sum_bound B (fun i => (v i)^2) 1 (by norm_num)
    (fun i _ => by simpa using pow_le_pow_left₀ (abs_nonneg _) (hv i) 2)
  rw [one_mul] at hbound
  exact (mul_le_mul_of_nonpos_left hbound (by simp)).trans
    (localMinimum_restricted_quadratic G h B v)

theorem weak_opposite_coarse {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (α : ℝ)
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ))
    (hu : ∀ i∈B,|u i|≤1/4) :
    oppositeCount G B j≤16*(n:ℝ)*variance B u+16*((outside B).card:ℝ)*(n:ℝ) := by
  have hp := weighted_opposite_budget G h B α j m u hθ hu 1 1
    (by norm_num) (by norm_num)
  have hc := weak_quadratic_lower G h B (fun i=>QuarterSupport.quarterCos (j i))
    (fun i=>cosine_field_abs (j i))
  have hs := weak_quadratic_lower G h B (fun i=>QuarterSupport.quarterSin (j i))
    (fun i=>sine_field_abs (j i))
  have hU := weak_sum_bound B (fun i=>|u i|) 1 (by norm_num)
    (fun i hi => (hu i hi).trans (by norm_num))
  have hUb := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg (outside B).card : (0:ℝ)≤_)
  nlinarith only [hp,hc,hs,hUb]

theorem weak_opposite_paid {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (α : ℝ)
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ))
    (hu : ∀ i∈B,|u i|≤1/4)
    (a b : ℝ) (ha : 1/4≤a ∧ a≤1) (hb : 1/4≤b ∧ b≤1)
    (hpay : 2*((outside B).card:ℝ)*(∑ i∈B,|u i|)≤
      a*restrictedQuadratic G θ B (fun i=>QuarterSupport.quarterCos (j i))+
      b*restrictedQuadratic G θ B (fun i=>QuarterSupport.quarterSin (j i))) :
    oppositeCount G B j≤16*(n:ℝ)*variance B u := by
  have hp := weighted_opposite_budget G h B α j m u hθ hu a b ha hb
  linarith only [hp,hpay]

theorem weakRetained_count_bound {n : ℕ} (hn : 0<n) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (ε Z : ℝ) (hε : 0<ε) (hsmall : ε≤1)
    (hb : ((outside B).card:ℝ)≤ε^2*(n:ℝ)/100)
    (hop : oppositeCount G B j≤(n:ℝ)*Z) :
    ε*((B \ weakRetained G B j ε).card:ℝ)≤2*Z := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hh := weakRetained_markov G B j ε
  have hhalf : ε*(n:ℝ)/2≤ε*(n:ℝ)-((outside B).card:ℝ) := by
    have hprod := mul_le_mul_of_nonneg_right hsmall (show 0≤ε*(n:ℝ) by positivity)
    nlinarith only [hb,hprod,mul_pos hε hnR]
  have hscale := mul_le_mul_of_nonneg_right hhalf
    (Nat.cast_nonneg (B \ weakRetained G B j ε).card : (0:ℝ)≤_)
  apply (mul_le_mul_left hnR).mp
  nlinarith only [hscale,hh,hop]

theorem weakRetained_card {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (α : ℝ)
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1) (hu : ∀ i∈B,|u i|≤ε/4)
    (hb : ((outside B).card:ℝ)≤ε^2*(n:ℝ)/100) :
    ((outside (weakRetained G B j ε)).card:ℝ)≤3*ε*(n:ℝ) := by
  let C := weakRetained G B j ε
  have hcount : ((B \ C).card:ℝ)+((outside B).card:ℝ)=((outside C).card:ℝ) := by
    have hh := Finset.card_sdiff_add_card_eq_card (weakRetained_subset G B j ε)
    change (B \ C).card+C.card=B.card at hh
    have hh' : (B \ C).card+(outside B).card=(outside C).card := by
      have h1 := outside_card_add B
      have h2 := outside_card_add C
      omega
    exact_mod_cast hh'
  have hop := weak_opposite_coarse G h B α j m u hθ (fun i hi => (hu i hi).trans (by linarith only [hsmall]))
  have hV : variance B u≤(ε/4)^2*(n:ℝ) := by
    apply weak_sum_bound B (fun i=>(u i)^2) _ (by positivity)
    intro i hi
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hu i hi) 2
  have ht := weakRetained_count_bound hn G B j ε
    (16*variance B u+16*((outside B).card:ℝ)) hε hsmall hb (by nlinarith only [hop])
  have heb := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (outside B).card : (0:ℝ)≤_)
  rw [← hcount]
  apply (mul_le_mul_left hε).mp
  change ε*((B \ C).card:ℝ)≤_ at ht
  nlinarith only [ht,hV,hb,heb,mul_nonneg (sq_nonneg ε) (Nat.cast_nonneg n : (0:ℝ)≤_)]

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.weakRetained_card
#print axioms KuramotoCore.Round12.WeakStray.weak_opposite_paid
