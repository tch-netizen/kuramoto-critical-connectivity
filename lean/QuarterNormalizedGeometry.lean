import QuarterRepairedDegreeFloor
import QuarterGlobalMoment

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

theorem normalized_flow_geometry (S : Fin 4 → ℝ) (N F μ : ℝ)
    (hN : 0<N) (hS : ∀ i,0<S i) (hs : (∑ i,S i)=N)
    (hl : ∀ i,S i*(μ*N-S i)/2≤F) (hu : ∀ i,F≤S i*S (i+1)) :
    (∀ i,0<S i/N) ∧ (∑ i,S i/N)=1 ∧
    (∀ i,(S i/N)*(μ-S i/N)/2≤F/N^2 ∧ F/N^2≤(S i/N)*(S (i+1)/N)) ∧
    (∀ i,μ≤S i/N+2*(S (i+1)/N)) ∧ (∀ i,μ≤S i/N+2*(S (i+3)/N)) := by
  have hn : N≠0 := ne_of_gt hN
  have hp : ∀ i,0<S i/N := fun i => div_pos (hS i) hN
  have hf : ∀ i,(S i/N)*(μ-S i/N)/2≤F/N^2 ∧ F/N^2≤(S i/N)*(S (i+1)/N) := by
    intro i
    have he : (S i/N)*(μ-S i/N)/2=(S i*(μ*N-S i)/2)/N^2 := by
      field_simp [hn]
      ring_nf
      simp
    have he2 : (S i/N)*(S (i+1)/N)=(S i*S (i+1))/N^2 := by rw [div_mul_div_comm,pow_two]
    rw [he,he2]
    exact ⟨div_le_div_of_nonneg_right (hl i) (sq_nonneg N),
      div_le_div_of_nonneg_right (hu i) (sq_nonneg N)⟩
  obtain ⟨hn1,hn3⟩ := common_flow_neighbor_bounds μ (F/N^2) (fun i => S i/N) hp hf
  refine ⟨hp,?_,hf,hn1,hn3⟩
  rw [← Finset.sum_div,hs,div_self hn]

theorem repaired_flow_mass_bounds {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (F μ : ℝ) (hV : ∀ l a b,V l a b≤1)
    (hs : ∀ l,(∑ a,repairedDegree B j V l a)=F)
    (hfloor : ∀ l a,μ*(B.card : ℝ)-((group B j l).card : ℝ)≤2*repairedDegree B j V l a) :
    ∀ l,((group B j l).card : ℝ)*(μ*(B.card : ℝ)-((group B j l).card : ℝ))/2≤F ∧
      F≤((group B j l).card : ℝ)*((group B j (l+1)).card : ℝ) := by
  intro l
  have hc (k : Fin 4) : Fintype.card (retainedQuarterVertices B j k)=(group B j k).card :=
    Fintype.card_coe _
  constructor
  · have hh := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => hfloor l a)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,hs,hc] at hh
    linarith only [hh]
  · rw [← hs l]
    calc
      _≤∑ _a : retainedQuarterVertices B j l,((group B j (l+1)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro a _ha
        calc
          _≤∑ _b : retainedQuarterVertices B j (l+1),(1 : ℝ) :=
            Finset.sum_le_sum (fun b _ => hV l a b)
          _=_ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,hc]
      _=_ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc]

/-- Retained fractional graphs have precisely the normalized mass/common-flow
geometry required by the full moment-domain theorem. -/
theorem normalized_repaired_geometry {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (F μ : ℝ) (hB : 0<(B.card : ℝ)) (hgroup : ∀ l,0<((group B j l).card : ℝ))
    (hV : ∀ l a b,V l a b≤1) (hs : ∀ l,(∑ a,repairedDegree B j V l a)=F)
    (hfloor : ∀ l a,μ*(B.card : ℝ)-((group B j l).card : ℝ)≤2*repairedDegree B j V l a) :
    let X := fun l => ((group B j l).card : ℝ)/(B.card : ℝ)
    (∀ l,0<X l) ∧ (∑ l,X l)=1 ∧
    (∀ l,X l*(μ-X l)/2≤F/(B.card : ℝ)^2 ∧ F/(B.card : ℝ)^2≤X l*X (l+1)) ∧
    (∀ l,μ≤X l+2*X (l+1)) ∧ (∀ l,μ≤X l+2*X (l+3)) := by
  have hh := repaired_flow_mass_bounds B j V F μ hV hs hfloor
  exact normalized_flow_geometry (fun l => ((group B j l).card : ℝ)) (B.card : ℝ) F μ
    hB hgroup (group_card_sum B j) (fun l => (hh l).1) (fun l => (hh l).2)

theorem repaired_floor_change_normalization {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (μ : ℝ) (hμ : 0≤μ)
    (hfloor : ∀ l a,μ*(n : ℝ)-((group B j l).card : ℝ)≤2*repairedDegree B j V l a) :
    ∀ l a,μ*(B.card : ℝ)-((group B j l).card : ℝ)≤2*repairedDegree B j V l a := by
  have hb : (B.card : ℝ)≤n := by
    exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
  intro l a
  have hh := mul_le_mul_of_nonneg_left hb hμ
  linarith only [hh,hfloor l a]

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.normalized_repaired_geometry
#print axioms KuramotoCore.QuarterRepair.repaired_floor_change_normalization
