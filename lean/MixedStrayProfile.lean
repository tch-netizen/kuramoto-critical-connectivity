import MixedStrayActual
import OrdinaryQuarterProfile
import QuarterRetainedProfile

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray
open TinyTrial PhysicalDual QuarterRepair

theorem finiteMean_l1_bound {A : Type} [Fintype A] (u : A→ℝ) :
    (Fintype.card A : ℝ)*|finiteMean u|≤∑ a,|u a| := by
  by_cases hA : Fintype.card A=0
  · rw [hA,Nat.cast_zero,zero_mul]
    exact Finset.sum_nonneg (fun a _=>abs_nonneg _)
  have hh := finite_mean_sum_zero u (Nat.pos_of_ne_zero hA)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  rw [← abs_of_nonneg (Nat.cast_nonneg (Fintype.card A) : (0 : ℝ)≤_),← abs_mul,
    ← sub_eq_zero.mp hh]
  exact Finset.abs_sum_le_sum_abs _ _

theorem finiteMean_centered_l1 {A : Type} [Fintype A] (u : A→ℝ) :
    (∑ a,|u a-finiteMean u|)≤2*(∑ a,|u a|) := by
  calc
    _ ≤ ∑ a,(|u a|+|finiteMean u|) := Finset.sum_le_sum (fun a _=>abs_sub _ _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      linarith only [finiteMean_l1_bound u]

theorem quarterProfileTest_l1 {n : ℕ} (B R : Finset (Fin n)) (hR : R⊆B)
    (j : Fin n→Fin 4) (u : Phase n) (r : Fin 4→ℝ) (hr : ∀ l,|r l|≤4) :
    (∑ i∈B,|quarterProfileTest R j u r i|)≤8*(∑ i∈B,|u i|) := by
  classical
  have he : (∑ i∈B,|quarterProfileTest R j u r i|)=∑ i∈R,|quarterProfileTest R j u r i| := by
    symm
    apply Finset.sum_subset hR
    intro a _ha hna
    simp only [quarterProfileTest,if_neg hna,abs_zero]
  rw [he]
  have hmono : (∑ i∈R,|u i|)≤∑ i∈B,|u i| :=
    Finset.sum_le_sum_of_subset_of_nonneg hR (fun _ _ _=>abs_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ)≤8))
  rw [← retained_grouped_sum R j (fun i=>|quarterProfileTest R j u r i|),
    ← retained_grouped_sum R j (fun i=>|u i|),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _hl
  simp_rw [quarterProfileTest_value R j u r l,quarterProfile_value R j u l,abs_mul,← Finset.mul_sum]
  let w := fun a : retainedQuarterVertices R j l=>u a.val
  have hh := finiteMean_centered_l1 w
  have hp := mul_le_mul (hr l) hh (Finset.sum_nonneg (fun a _=>abs_nonneg _))
    (by norm_num : (0 : ℝ)≤4)
  change |r l| * (∑ a,|w a-finiteMean w|)≤8*(∑ a,|w a|)
  linarith only [hp]

theorem quarterProfileTest_pointwise {n : ℕ} (B R : Finset (Fin n)) (hR : R⊆B)
    (j : Fin n→Fin 4) (u : Phase n) (r : Fin 4→ℝ) (hr : ∀ l,|r l|≤4)
    (ε : ℝ) (hε : 0≤ε) (hu : ∀i∈B,|u i|≤ε) (i : Fin n) :
    |quarterProfileTest R j u r i|≤8*ε := by
  by_cases hi : i∈R
  · let A := retainedQuarterVertices R j (j i)
    let w := fun a : A=>u a.val
    have ha : Nonempty A := ⟨⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩⟩
    have hc : (0 : ℝ)<Fintype.card A := by exact_mod_cast Fintype.card_pos_iff.mpr ha
    have hm : |finiteMean w|≤ε := by
      apply le_of_mul_le_mul_left _ hc
      apply (finiteMean_l1_bound w).trans
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        Finset.sum_le_sum (s:=Finset.univ) (fun a (_ : a∈(Finset.univ : Finset A))=>
          show |w a|≤ε from hu a.val (hR (Finset.mem_filter.mp a.property).1))
    have hq : |quarterProfile R j u i|≤2*ε := by
      change |u i-finiteMean w|≤_
      linarith only [abs_sub (u i) (finiteMean w),hu i (hR hi),hm]
    rw [quarterProfileTest,if_pos hi,abs_mul]
    have hp := mul_le_mul (hr (j i)) hq (abs_nonneg _) (by norm_num : (0 : ℝ)≤4)
    linarith only [hp]
  · rw [quarterProfileTest,if_neg hi,abs_zero]
    positivity

/-- The same two weighted trials can use arbitrary bounded centered profile
coefficients and any retained subset of the near-quarter vertices. -/
theorem localMinimum_mixed_profile_strays {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (α : ℝ)
    (B : Finset (Fin n))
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
    (R : Finset (Fin n)) (hR : R⊆B) (r p : Fin 4→ℝ)
    (hr : ∀l,|r l|≤4) (hp : ∀l,|p l|≤4) (ht : ∀i∈B,|t i|≤1/8) :
    (η*s^2/2048)*(n : ℝ)*((outside B).card : ℝ)≤
      a*restrictedQuadratic G θ B (fun i=>QuarterSupport.quarterCos (j i)+quarterProfileTest R j t r i)+
      b*restrictedQuadratic G θ B (fun i=>QuarterSupport.quarterSin (j i)+quarterProfileTest R j t p i) := by
  let f := fun i=>QuarterSupport.quarterCos (j i)+quarterProfileTest R j t r i
  let g := fun i=>QuarterSupport.quarterSin (j i)+quarterProfileTest R j t p i
  by_cases hB : (outside B).Nonempty
  · apply localMinimum_mixed_compatible_far_strays hn G h α B hB j m t hθ μ E O a b η s
      hE hO hd h0 h2 h1 h3 hμ hdegree ha hb hη hη1 hs hs1 hsmall hfirst hsecond hfar f g
    · intro i _hi
      simpa [f] using quarterProfileTest_pointwise B R hR j t r hr (1/8) (by norm_num) ht i
    · intro i _hi
      simpa [g] using quarterProfileTest_pointwise B R hR j t p hp (1/8) (by norm_num) ht i
    · simpa only [f,add_sub_cancel_left] using quarterProfileTest_l1 B R hR j t r hr
    · simpa only [g,add_sub_cancel_left] using quarterProfileTest_l1 B R hR j t p hp
  · have hc : (outside B).card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hB)
    have hf := localMinimum_restricted_quadratic G h B f
    have hg := localMinimum_restricted_quadratic G h B g
    simp only [hc,Nat.cast_zero,neg_zero,zero_mul,mul_zero] at hf hg ⊢
    exact add_nonneg (mul_nonneg (by linarith only [ha.1] : 0≤a) hf)
      (mul_nonneg (by linarith only [hb.1] : 0≤b) hg)

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.quarterProfileTest_pointwise
#print axioms KuramotoCore.Round12.WeakStray.quarterProfileTest_l1
#print axioms KuramotoCore.Round12.WeakStray.localMinimum_mixed_profile_strays
