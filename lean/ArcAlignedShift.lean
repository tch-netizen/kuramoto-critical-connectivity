import ArcProjection

namespace KuramotoCore.Round12.Arc

variable {n : ℕ}

theorem aligned_turn (θ : Phase n) (β : ℝ)
    (hc : (9/10:ℝ)*(n:ℝ)≤(∑j,Real.cos (4*θ j-4*β)))
    (hs : (∑j,Real.sin (4*θ j-4*β))=0) (i : Fin 4) :
    (9/10:ℝ)*(n:ℝ)≤(∑j,Real.cos (4*θ j-4*(β+QuarterSupport.angle i))) ∧
      (∑j,Real.sin (4*θ j-4*(β+QuarterSupport.angle i)))=0 := by
  have he (j : Fin n) : 4*θ j-4*(β+QuarterSupport.angle i)=
      (4*θ j-4*β)+(-(i.val:ℤ):ℤ)*(2*Real.pi) := by
    unfold QuarterSupport.angle
    push_cast
    ring
  simp only [he,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]
  exact ⟨hc,hs⟩

theorem aligned_projection_bound (θ : Phase n) (β R : ℝ)
    (hc : (9/10:ℝ)*(n:ℝ)≤(∑j,Real.cos (4*θ j-4*β)))
    (hs : (∑j,Real.sin (4*θ j-4*β))=0)
    (h : ∀γ : ℝ,(9/10:ℝ)*(n:ℝ)≤(∑j,Real.cos (4*θ j-4*γ)) →
      (∑j,Real.sin (4*θ j-4*γ))=0 → (∑j,Real.cos (θ j-γ))≤R*(n:ℝ)) :
    |∑j,Real.cos (θ j-β)|≤R*(n:ℝ) ∧ |∑j,Real.sin (θ j-β)|≤R*(n:ℝ) := by
  have hv (i : Fin 4) :
      (∑j,Real.cos (θ j-β))*C i+(∑j,Real.sin (θ j-β))*S i≤R*(n:ℝ) := by
    have he := aligned_turn θ β hc hs i
    have ha (j : Fin n) : Real.cos (θ j-(β+QuarterSupport.angle i))=
        Real.cos (θ j-β)*C i+Real.sin (θ j-β)*S i := by
      rw [←sub_sub,Real.cos_sub (θ j-β) (QuarterSupport.angle i),
        (QuarterSupport.angle_trig i).1,(QuarterSupport.angle_trig i).2]
      rfl
    simpa only [ha,Finset.sum_add_distrib,←Finset.sum_mul] using h _ he.1 he.2
  have h1 := hv 1
  have h2 := hv 2
  have h3 := hv 3
  norm_num [C,S] at h1
  change (∑j,Real.cos (θ j-β))*(-1)+(∑j,Real.sin (θ j-β))*0≤R*(n:ℝ) at h2
  change (∑j,Real.cos (θ j-β))*0+(∑j,Real.sin (θ j-β))*(-1)≤R*(n:ℝ) at h3
  exact ⟨abs_le.mpr ⟨by linarith only [h2],h _ hc hs⟩,
    abs_le.mpr ⟨by linarith only [h3],h1⟩⟩

theorem aligned_sine_bound (θ : Phase n) (β R : ℝ)
    (hc : (9/10:ℝ)*(n:ℝ)≤(∑j,Real.cos (4*θ j-4*β)))
    (hs : (∑j,Real.sin (4*θ j-4*β))=0)
    (h : ∀γ : ℝ,(9/10:ℝ)*(n:ℝ)≤(∑j,Real.cos (4*θ j-4*γ)) →
      (∑j,Real.sin (4*θ j-4*γ))=0 → (∑j,Real.cos (θ j-γ))≤R*(n:ℝ)) :
    orderNormSq θ≤2*(R*(n:ℝ))^2 := by
  obtain ⟨hX,hY⟩ := aligned_projection_bound θ β R hc hs h
  have hx := pow_le_pow_left₀ (abs_nonneg _) hX 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) hY 2
  rw [sq_abs] at hx hy
  rw [←orderNormSq_sub_const θ β]
  unfold orderNormSq cosOrder sinOrder
  linarith only [hx,hy]

end KuramotoCore.Round12.Arc

#print axioms KuramotoCore.Round12.Arc.aligned_sine_bound
