import HessianSufficiency

open scoped BigOperators

namespace KuramotoCore.Biregular

variable {F G : Type*} [Fintype F] [Fintype G]

noncomputable def mean (f : F → ℝ) : ℝ := (1/(Fintype.card F : ℝ))*∑ a, f a
noncomputable def deviation (f : F → ℝ) (a : F) : ℝ := f a-mean f
noncomputable def variance (f : F → ℝ) : ℝ := ∑ a, (deviation f a)^2
noncomputable def pair (w : F → G → ℝ) (f : F → ℝ) (g : G → ℝ) : ℝ :=
  ∑ a, ∑ b, w a b*(f a-g b)^2

theorem mean_sum (hm : 0 < Fintype.card F) (f : F → ℝ) :
    (∑ a, f a) = (Fintype.card F : ℝ)*mean f := by
  have hmR : (Fintype.card F : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hm
  unfold mean
  field_simp

theorem deviation_sum (hm : 0 < Fintype.card F) (f : F → ℝ) :
    (∑ a, deviation f a)=0 := by
  unfold deviation
  rw [Finset.sum_sub_distrib,mean_sum hm]
  simp

theorem restore (f : F → ℝ) (a : F) : f a=mean f+deviation f a := by
  unfold deviation; ring

theorem variance_nonneg (f : F → ℝ) : 0 ≤ variance f :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem variance_identity (hm : 0 < Fintype.card F) (f : F → ℝ) :
    (∑ a, (f a)^2) = (Fintype.card F : ℝ)*(mean f)^2+variance f := by
  have ht (a : F) : (f a)^2 = (mean f)^2+2*mean f*deviation f a+(deviation f a)^2 := by
    rw [restore f a]; ring
  simp_rw [ht]
  simp [variance,Finset.sum_add_distrib,← Finset.mul_sum,deviation_sum hm]

theorem weighted_left (w : F → G → ℝ) (d : ℝ)
    (hrow : ∀ a, ∑ b, w a b=d) (f : F → ℝ) :
    (∑ a, ∑ b, w a b*f a)=d*∑ a, f a := by
  simp_rw [← Finset.sum_mul,hrow]
  rw [Finset.mul_sum]

theorem weighted_right (w : F → G → ℝ) (d : ℝ)
    (hcol : ∀ b, ∑ a, w a b=d) (g : G → ℝ) :
    (∑ a, ∑ b, w a b*g b)=d*∑ b, g b := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,hcol]
  rw [Finset.mul_sum]

theorem pair_decomposition (hF : 0 < Fintype.card F) (hG : 0 < Fintype.card G)
    (w : F → G → ℝ) (ρ : ℝ)
    (hrow : ∀ a, ∑ b, w a b=ρ*(Fintype.card G : ℝ))
    (hcol : ∀ b, ∑ a, w a b=ρ*(Fintype.card F : ℝ)) (f : F → ℝ) (g : G → ℝ) :
    pair w f g = ρ*(Fintype.card F : ℝ)*(Fintype.card G : ℝ)*(mean f-mean g)^2+
      pair w (deviation f) (deviation g) := by
  have ht (a : F) (b : G) : w a b*(f a-g b)^2 =
      w a b*(mean f-mean g)^2+2*(mean f-mean g)*(w a b*deviation f a)-
      2*(mean f-mean g)*(w a b*deviation g b)+w a b*(deviation f a-deviation g b)^2 := by
    rw [restore f a,restore g b]; ring
  unfold pair
  simp_rw [ht]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [weighted_left w _ hrow (fun _ => (mean f-mean g)^2),
    weighted_left w _ hrow (deviation f),weighted_right w _ hcol (deviation g)]
  simp [deviation_sum hF,deviation_sum hG]
  ring

theorem pair_nonneg (w : F → G → ℝ) (hw : ∀ a b, 0≤w a b) (f : F → ℝ) (g : G → ℝ) :
    0≤pair w f g :=
  Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => mul_nonneg (hw a b) (sq_nonneg _)))

theorem deviation_pair_le (w : F → G → ℝ) (ρ : ℝ) (hw : ∀ a b, 0≤w a b)
    (hrow : ∀ a, ∑ b, w a b=ρ*(Fintype.card G : ℝ))
    (hcol : ∀ b, ∑ a, w a b=ρ*(Fintype.card F : ℝ)) (f : F → ℝ) (g : G → ℝ) :
    pair w (deviation f) (deviation g) ≤
      2*ρ*((Fintype.card G : ℝ)*variance f+(Fintype.card F : ℝ)*variance g) := by
  calc
    _ ≤ ∑ a, ∑ b, (2*(w a b*(deviation f a)^2)+2*(w a b*(deviation g b)^2)) := by
      apply Finset.sum_le_sum; intro a ha
      apply Finset.sum_le_sum; intro b hb
      have ht := mul_nonneg (hw a b) (sq_nonneg (deviation f a+deviation g b))
      nlinarith only [ht]
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum]
      rw [weighted_left w _ hrow,weighted_right w _ hcol]
      unfold variance
      ring

theorem signed_pair_lower (hF : 0 < Fintype.card F) (hG : 0 < Fintype.card G)
    (w : F → G → ℝ) (ρ c : ℝ) (hw : ∀ a b, 0≤w a b)
    (hrow : ∀ a, ∑ b, w a b=ρ*(Fintype.card G : ℝ))
    (hcol : ∀ b, ∑ a, w a b=ρ*(Fintype.card F : ℝ)) (f : F → ℝ) (g : G → ℝ) :
    c*ρ*(Fintype.card F : ℝ)*(Fintype.card G : ℝ)*(mean f-mean g)^2+
      2*min c 0*ρ*((Fintype.card G : ℝ)*variance f+(Fintype.card F : ℝ)*variance g)
      ≤ c*pair w f g := by
  rw [pair_decomposition hF hG w ρ hrow hcol f g]
  by_cases hc : 0≤c
  · rw [min_eq_right hc]
    have hp := mul_nonneg hc (pair_nonneg w hw (deviation f) (deviation g))
    nlinarith only [hp]
  · rw [min_eq_left (le_of_not_ge hc)]
    have hp := mul_le_mul_of_nonpos_left (deviation_pair_le w ρ hw hrow hcol f g) (le_of_not_ge hc)
    nlinarith only [hp]

theorem full_pair (hF : 0 < Fintype.card F) (hG : 0 < Fintype.card G)
    (f : F → ℝ) (g : G → ℝ) :
    pair (fun _ _ => 1) f g = (Fintype.card F : ℝ)*(Fintype.card G : ℝ)*(mean f-mean g)^2+
      (Fintype.card G : ℝ)*variance f+(Fintype.card F : ℝ)*variance g := by
  have ht (a : F) (b : G) : (f a-g b)^2 = (mean f-mean g)^2+
      2*(mean f-mean g)*deviation f a-2*(mean f-mean g)*deviation g b+
      (deviation f a)^2+(deviation g b)^2-2*deviation f a*deviation g b := by
    rw [restore f a,restore g b]; ring
  unfold pair
  simp only [one_mul]
  simp_rw [ht]
  simp [variance,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,deviation_sum hF,deviation_sum hG]
  ring

end KuramotoCore.Biregular

#print axioms KuramotoCore.Biregular.signed_pair_lower
#print axioms KuramotoCore.Biregular.full_pair
