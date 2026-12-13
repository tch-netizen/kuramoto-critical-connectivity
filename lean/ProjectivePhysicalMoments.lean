import ProjectiveMomentDomain

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.ProjectiveMoments

def quarterSet {n : ℕ} (j : Fin n → Fin 4) (r : Fin 4) : Finset (Fin n) :=
  Finset.univ.filter (fun i => j i=r)

theorem sum_quarter_sets {n : ℕ} (j : Fin n → Fin 4) (f : Phase n) :
    (∑ r, ∑ i ∈ quarterSet j r, f i) = ∑ i, f i := by
  simp only [quarterSet, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp

theorem sum_quarter_cards {n : ℕ} (j : Fin n → Fin 4) :
    (∑ r, ((quarterSet j r).card : ℝ)) = n := by
  simpa using sum_quarter_sets j (fun _ => 1)

theorem sum_quarter_moments {n : ℕ} (j : Fin n → Fin 4)
    (w a : Phase n) (k : ℕ) :
    (∑ r, moment (quarterSet j r) w a k) = ∑ i, w i*a i^k := by
  exact sum_quarter_sets j (fun i => w i*a i^k)

/-- The moment-domain hypotheses are satisfied by actual maximizing-quarter data. -/
theorem physical_moment_data {n : ℕ} (θ : Phase n) (φ : ℝ) (j : Fin n → Fin 4)
    (hselected : ∀ i, Real.cos (Projective.offset θ φ j i)=QuarterCenter.c θ φ i)
    (S : Finset (Fin n)) :
    (∀ i ∈ S, 0≤QuarterCenter.c θ φ i) ∧
    (∀ i ∈ S, |Projective.coordinate θ φ j i|≤1) ∧
    (∀ i ∈ S, QuarterCenter.c θ φ i *
      Real.sqrt (1+(Projective.coordinate θ φ j i)^2)=1) := by
  refine ⟨fun i _ => (QuarterCenter.c_pos θ φ i).le,
    fun i _ => Projective.selected_coordinate_abs_le_one θ φ j hselected i, ?_⟩
  intro i hi
  rw [Projective.selected_radical_identity θ φ j hselected i]
  exact mul_one_div_cancel (ne_of_gt (QuarterCenter.c_pos θ φ i))

theorem physical_hankel_posSemidef {n : ℕ} (θ : Phase n) (φ : ℝ)
    (j : Fin n → Fin 4) (S : Finset (Fin n)) (k : ℕ) :
    (hankel S (QuarterCenter.c θ φ) (Projective.coordinate θ φ j) k).PosSemidef :=
  hankel_posSemidef S _ _ k (fun i _ => (QuarterCenter.c_pos θ φ i).le)

theorem physical_localizer_posSemidef {n : ℕ} (θ : Phase n) (φ : ℝ)
    (j : Fin n → Fin 4)
    (hselected : ∀ i, Real.cos (Projective.offset θ φ j i)=QuarterCenter.c θ φ i)
    (S : Finset (Fin n)) (k : ℕ) :
    (hankel S (localizerWeight (QuarterCenter.c θ φ) (Projective.coordinate θ φ j))
      (Projective.coordinate θ φ j) k).PosSemidef := by
  obtain ⟨hw,ha,_⟩ := physical_moment_data θ φ j hselected S
  exact localizer_posSemidef S _ _ k hw ha

theorem physical_total_second {n : ℕ} (θ : Phase n) (φ : ℝ)
    (j : Fin n → Fin 4)
    (hselected : ∀ i, Real.cos (Projective.offset θ φ j i)=QuarterCenter.c θ φ i) :
    (∑ r, moment (quarterSet j r) (QuarterCenter.c θ φ)
      (Projective.coordinate θ φ j) 2) = QuarterCenter.V θ φ := by
  rw [sum_quarter_moments]
  exact Projective.selected_variance_identity θ φ j hselected

theorem physical_total_first {n : ℕ} (θ : Phase n) (φ : ℝ)
    (j : Fin n → Fin 4)
    (hzero : (∑ i, Real.sin (Projective.offset θ φ j i))=0) :
    (∑ r, moment (quarterSet j r) (QuarterCenter.c θ φ)
      (Projective.coordinate θ φ j) 1) = 0 := by
  rw [sum_quarter_moments]
  simpa only [pow_one] using Projective.selected_balance_identity θ φ j hzero

theorem physical_total_loss {n : ℕ} (θ : Phase n) (φ : ℝ)
    (j : Fin n → Fin 4) :
    (∑ r, loss (quarterSet j r) (QuarterCenter.c θ φ)
      (Projective.coordinate θ φ j)) = n-QuarterCenter.Y θ φ := by
  simp only [loss, Finset.sum_sub_distrib, sum_quarter_cards, sum_quarter_moments,
    pow_zero, mul_one, QuarterCenter.Y]

end KuramotoCore.Round12.ProjectiveMoments

end

#print axioms KuramotoCore.Round12.ProjectiveMoments.physical_moment_data
#print axioms KuramotoCore.Round12.ProjectiveMoments.physical_localizer_posSemidef
#print axioms KuramotoCore.Round12.ProjectiveMoments.physical_total_second
