import SectorTrial

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current Quartic Hull

variable {n m d b : ℕ}

/-- The profile coefficients may depend on the measured masses and deficit.
    They need only be nonnegative, since every score has the same sign
    after integration. -/
theorem mixture_exclude (hn : 0<n) (G : Graph n) {θ : Phase n}
    (hl : IsLocalMinimum G θ) {μ D : ℝ} (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (hD : 0<D) (hR : av (fun i=>Real.cos (4*θ i))=1-D)
    (p : Fin n → Four) (t : Fin m → Trial n d b)
    (ht : ∀k,(t k).Valid θ p) (w : Fin m → ℝ) (hw : ∀k,0≤w k)
    (hs : ∀i,0<∑k,w k*(t k).score μ D (avg p) i) : False := by
  have he := density_average hn θ hR
  have h₁ (k : Fin m) := score_nonpos (t k) θ p G hl hd he hD.le (ht k)
  have h₂ : av (fun i=>density θ i*(∑k,w k*(t k).score μ D (avg p) i))≤0 := by
    simp_rw [Finset.mul_sum]
    rw [mean_sum]
    refine Finset.sum_nonpos (fun k _=>?_)
    simp_rw [mul_left_comm (density θ _) (w k)]
    rw [av_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hw k) (h₁ k)
  have hp : ∃i,0<density θ i := by
    by_contra! h
    have hz : av (density θ)≤0 :=
      div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos (fun i _=>h i)) (Nat.cast_nonneg n)
    linarith only [hz,he,hD]
  obtain ⟨i,hi⟩ := hp
  apply not_lt_of_ge h₂
  apply div_pos _ (by exact_mod_cast hn : (0:ℝ)<n)
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (by unfold density; positivity) (hs j).le
  · exact ⟨i,Finset.mem_univ _,mul_pos hi (hs i)⟩

def Represents (m d b : ℕ) (μ D : ℝ) (M : Four) : Prop :=
  ∀{n : ℕ} (θ : Phase n) (j : Fin n → Fin 4),
    (∀i,Sector (j i) (θ i)) →
    av (fun i=>Real.cos (4*θ i))=1-D →
    av (fun i=>Real.sin (4*θ i))=0 → mass j=M →
    ∃(t : Fin m → Trial n d b) (w : Fin m → ℝ),
      (∀k,(t k).Valid θ (fun i=>label (j i))) ∧
      (∀k,0≤w k) ∧ (∀i,0<∑k,w k*(t k).score μ D M i)

theorem Represents.excludes {μ D x y z : ℝ} (hc : Represents m d b μ D (boxes x y z))
    (hn : 0<n) (G : Graph n) (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (hD : 0<D) (hf : Feasible G (1-D) x y z) : False := by
  obtain ⟨θ,j,hl,_,hR,hs,hj,hb⟩ := hf
  obtain ⟨t,w,ht,hw,hq⟩ := hc θ j hj hR hs hb
  rw [←hb] at hq
  exact mixture_exclude hn G hl hd hD hR (fun i=>label (j i)) t ht w hw hq

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.mixture_exclude
#print axioms KuramotoCore.Round12.SectorTrial.Represents.excludes
