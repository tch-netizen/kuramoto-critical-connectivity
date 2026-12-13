import QuarterTrimError
import NearQuarterNonsynchronousRepair

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

noncomputable def quarterSineBlock {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (u : Phase n) (l : Fin 4) : ℝ :=
  ∑ a ∈ group B j l,∑ b ∈ group B j (l+1),edge G a b*Real.sin (u a-u b)

theorem forward_curvature_eq_sine {n : ℕ} (G : Graph n) (θ : Phase n) (α : ℝ)
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ)) (l : Fin 4) :
    quarterCurvature G θ j l (l+1)=quarterSineBlock G Finset.univ j u l := by
  unfold quarterCurvature quarterSineBlock
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have hc := (pair_trig_of_lifts θ α j m u hθ a b).1
  rw [(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2] at hc
  have ht : QuarterSupport.pairCos l (l+1)=0 ∧ QuarterSupport.pairSin l (l+1)= -1 := by
    fin_cases l <;> norm_num [QuarterSupport.pairCos,QuarterSupport.pairSin,
      QuarterSupport.quarterCos,QuarterSupport.quarterSin,Fin.add_def]
  rw [ht.1,ht.2] at hc
  rw [hc]
  ring

theorem quarterSineBlock_filtered {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (u : Phase n) (l : Fin 4) :
    quarterSineBlock G B j u l=
      ∑ a ∈ B,∑ b ∈ B,if j a=l ∧ j b=l+1 then edge G a b*Real.sin (u a-u b) else 0 := by
  classical
  unfold quarterSineBlock group
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _ha
  by_cases hj : j a=l <;> simp [hj]

theorem retainedQuarter_function_sum {n : ℕ} (B : Finset (Fin n))
    (j : Fin n → Fin 4) (l : Fin 4) (f : Phase n) :
    (∑ a : retainedQuarterVertices B j l,f a.val)=∑ a ∈ group B j l,f a := by
  change (∑ a : group B j l,f a.val)=_
  exact Finset.sum_coe_sort _ _

theorem quarterSineBlock_typed {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (u : Phase n) (l : Fin 4) :
    quarterSineBlock G B j u l=
      ∑ a : retainedQuarterVertices B j l,∑ b : retainedQuarterVertices B j (l+1),
        edge G a.val b.val*Real.sin (u a.val-u b.val) := by
  change quarterSineBlock G B j u l=
    ∑ a : group B j l,∑ b : group B j (l+1),edge G a.val b.val*Real.sin (u a.val-u b.val)
  calc
    _ = ∑ a : group B j l,∑ b ∈ group B j (l+1),edge G a.val b*Real.sin (u a.val-u b) := by
      exact (Finset.sum_coe_sort (group B j l)
        (fun a => ∑ b ∈ group B j (l+1),edge G a b*Real.sin (u a-u b))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _ha
      exact (Finset.sum_coe_sort (group B j (l+1))
        (fun b => edge G a.val b*Real.sin (u a.val-u b))).symm

theorem retained_abs_sum_le {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (u : Phase n) (l : Fin 4) :
    (∑ a : retainedQuarterVertices B j l,|u a.val|)≤∑ a,|u a| := by
  rw [retainedQuarter_function_sum B j l (fun a => |u a|)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => abs_nonneg _)

noncomputable def repairedWeightedMean {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (u : Phase n)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (l : Fin 4) : ℝ := ∑ a,u a.val*(∑ b,V l a b)

theorem repaired_mean_difference {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (u : Phase n)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (hbalance : ∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c) (l : Fin 4) :
    (∑ a,∑ b,V l a b*(u a.val-u b.val))=
      repairedWeightedMean B j u V l-repairedWeightedMean B j u V (l+1) := by
  rw [finite_bipartite_mean_difference]
  simp_rw [hbalance]
  rfl

/-- The full physical cycle coefficient is close to the repaired weighted
mean difference. Sine, trim, and edge-deletion errors are all explicit. -/
theorem physical_repaired_mean_error {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0≤ε) (hsmall : ε≤1/50) (hu : ∀ a,|u a|≤ε)
    (V : (l : Fin 4) → retainedQuarterVertices (oppositeGoodSet G j ε) j l →
      retainedQuarterVertices (oppositeGoodSet G j ε) j (l+1) → ℝ)
    (hV : ∀ l a b,V l a b≤edge G a.val b.val)
    (hretain : ∀ l a b,(1-48000*ε)*edge G a.val b.val≤V l a b)
    (hbalance : ∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c) (l : Fin 4) :
    |quarterCurvature G θ j l (l+1)-
      (repairedWeightedMean (oppositeGoodSet G j ε) j u V l-
        repairedWeightedMean (oppositeGoodSet G j ε) j u V (l+1))|≤
      96016*ε*(n : ℝ)*(∑ a,|u a|) := by
  classical
  let B := oppositeGoodSet G j ε
  let f := fun a b => if j a=l ∧ j b=l+1 then edge G a b*Real.sin (u a-u b) else 0
  have hf : ∀ a b,|f a b|≤2*ε := by
    intro a b
    dsimp [f]
    split_ifs
    · by_cases had : G.Adj a b
      · simp only [edge,had,if_true,one_mul]
        exact (Real.abs_sin_le_abs (x:=u a-u b)).trans ((abs_sub (u a) (u b)).trans
          (by linarith only [hu a,hu b]))
      · simp only [edge,had,if_false,zero_mul,abs_zero]
        positivity
    · simp only [abs_zero]
      positivity
  have htrim := physical_trim_sine_error hn G h α j m u hθ ε hε hsmall hu f hf
  change |(∑ a,∑ b,f a b)-(∑ a ∈ B,∑ b ∈ B,f a b)|≤_ at htrim
  have hfull : (∑ a,∑ b,f a b)=quarterCurvature G θ j l (l+1) := by
    rw [forward_curvature_eq_sine G θ α j m u hθ,quarterSineBlock_filtered]
  have hmain : (∑ a ∈ B,∑ b ∈ B,f a b)=quarterSineBlock G B j u l :=
    (quarterSineBlock_filtered G B j u l).symm
  rw [hfull,hmain] at htrim
  have herr := repaired_sine_block_error
    (fun (a : retainedQuarterVertices B j l) (b : retainedQuarterVertices B j (l+1)) => edge G a.val b.val)
    (V l) (fun a => u a.val) (fun b => u b.val) ε 48000
    (fun a b => edge_nonneg G a.val b.val) (fun a b => edge_le_one G a.val b.val)
    (hV l) (hretain l) hε (by linarith only [hsmall]) (by norm_num)
    (fun a => hu a.val) (fun b => hu b.val)
  rw [← quarterSineBlock_typed,repaired_mean_difference B j u V hbalance l] at herr
  have hcard (k : Fin 4) : (Fintype.card (retainedQuarterVertices B j k) : ℝ)≤n := by
    rw [show Fintype.card (retainedQuarterVertices B j k)=(group B j k).card from Fintype.card_coe _]
    exact_mod_cast (show (group B j k).card≤n by simpa using Finset.card_le_univ (group B j k))
  have hU : 0≤∑ a,|u a| := Finset.sum_nonneg (fun a _ => abs_nonneg _)
  have hprod (k r : Fin 4) :
      (Fintype.card (retainedQuarterVertices B j k) : ℝ)*
        (∑ a : retainedQuarterVertices B j r,|u a.val|)≤(n : ℝ)*(∑ a,|u a|) :=
    mul_le_mul (hcard k) (retained_abs_sum_le B j u r)
      (Finset.sum_nonneg (fun a _ => abs_nonneg _)) (Nat.cast_nonneg n)
  have hsum := add_le_add (hprod (l+1) l) (hprod l (l+1))
  have hm := mul_le_mul_of_nonneg_left hsum (show 0≤(48000+2)*ε by positivity)
  have ha := abs_sub_le (quarterCurvature G θ j l (l+1)) (quarterSineBlock G B j u l)
    (repairedWeightedMean B j u V l-repairedWeightedMean B j u V (l+1))
  nlinarith only [htrim,herr,hm,ha]

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.physical_repaired_mean_error
