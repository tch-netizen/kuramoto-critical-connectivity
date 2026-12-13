import RepairedKernelPairing

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

noncomputable def quarterMean {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (u : Phase n) (l : Fin 4) : ℝ := finiteMean (fun a : retainedQuarterVertices B j l => u a.val)

noncomputable def quarterProfile {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (u : Phase n) (a : Fin n) : ℝ := u a-quarterMean B j u (j a)

noncomputable def quarterProfileTest {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (u : Phase n) (r : Fin 4 → ℝ) (a : Fin n) : ℝ := if a∈B then r (j a)*quarterProfile B j u a else 0

theorem quarterProfile_value {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (u : Phase n) (l : Fin 4) (a : retainedQuarterVertices B j l) :
    quarterProfile B j u a.val=u a.val-quarterMean B j u l := by
  unfold quarterProfile
  rw [(Finset.mem_filter.mp a.property).2]

theorem quarterProfile_sum {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (u : Phase n) (hsize : ∀ l,0<(group B j l).card) (l : Fin 4) :
    (∑ a : retainedQuarterVertices B j l,quarterProfile B j u a.val)=0 := by
  simp_rw [quarterProfile_value B j u l]
  have hcard : Fintype.card (retainedQuarterVertices B j l)=(group B j l).card := Fintype.card_coe _
  exact finite_mean_sum_zero (fun a : retainedQuarterVertices B j l => u a.val) (by rw [hcard]; exact hsize l)

theorem quarterProfileTest_value {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (u : Phase n) (r : Fin 4 → ℝ) (l : Fin 4) (a : retainedQuarterVertices B j l) :
    quarterProfileTest B j u r a.val=r l*quarterProfile B j u a.val := by
  unfold quarterProfileTest
  rw [if_pos (Finset.mem_filter.mp a.property).1,(Finset.mem_filter.mp a.property).2]

theorem quarterProfileTest_centered {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (u : Phase n) (r : Fin 4 → ℝ) (hsize : ∀ l,0<(group B j l).card) :
    (∀ a,a∉B→quarterProfileTest B j u r a=0) ∧
    (∀ l,(∑ a : retainedQuarterVertices B j l,quarterProfileTest B j u r a.val)=0) := by
  constructor
  · intro a ha
    simp [quarterProfileTest,ha]
  · intro l
    simp_rw [quarterProfileTest_value B j u r l,← Finset.mul_sum,quarterProfile_sum B j u hsize l,mul_zero]

theorem centered_clique_identity {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (v : Phase n) (hsize : ∀ l,0<(group B j l).card)
    (hzero : ∀ l,(∑ a : retainedQuarterVertices B j l,v a.val)=0) :
    retainedCliqueEnergy B j v=
      ∑ l,((group B j l).card : ℝ)*(∑ a : retainedQuarterVertices B j l,(v a.val)^2) := by
  unfold retainedCliqueEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _hl
  have hcard : Fintype.card (retainedQuarterVertices B j l)=(group B j l).card := Fintype.card_coe _
  have hh := complete_pair_centered_identity (fun a : retainedQuarterVertices B j l => v a.val)
    (by rw [hcard]; exact hsize l)
  have hz : finiteMean (fun a : retainedQuarterVertices B j l => v a.val)=0 := by
    unfold finiteMean
    rw [hzero l,zero_div]
  simpa only [hcard,hz,sub_zero] using hh

theorem quarterProfile_energy {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (u : Phase n) (hsize : ∀ l,0<(group B j l).card) :
    retainedCliqueEnergy B j u=
      ∑ l,((group B j l).card : ℝ)*
        parentSquare (retainedQuarterVertices B j) (fun _ a => quarterProfile B j u a.val) l := by
  unfold retainedCliqueEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _hl
  have hcard : Fintype.card (retainedQuarterVertices B j l)=(group B j l).card := Fintype.card_coe _
  have hh := complete_pair_centered_identity (fun a : retainedQuarterVertices B j l => u a.val)
    (by rw [hcard]; exact hsize l)
  unfold parentSquare
  simp_rw [quarterProfile_value B j u l]
  simpa only [hcard] using hh

theorem quarterProfileTest_energy {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (u : Phase n) (r : Fin 4 → ℝ) (hsize : ∀ l,0<(group B j l).card) :
    retainedCliqueEnergy B j (quarterProfileTest B j u r)=
      ∑ l,((group B j l).card : ℝ)*
        parentSquare (retainedQuarterVertices B j) (fun _ a => quarterProfile B j u a.val) l*(r l)^2 := by
  rw [centered_clique_identity B j _ hsize (quarterProfileTest_centered B j u r hsize).2]
  apply Finset.sum_congr rfl
  intro l _hl
  simp_rw [quarterProfileTest_value B j u r l,mul_pow,← Finset.mul_sum]
  unfold parentSquare
  ring

theorem quarterProfile_weighted_representation {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (u : Phase n)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (F : ℝ) (hF : F≠0) (hflow : ∀ l,(∑ a,repairedDegree B j V l a)=F)
    (l : Fin 4) (a : retainedQuarterVertices B j l) :
    u a.val-repairedWeightedMean B j u V l/F=quarterProfile B j u a.val-
      parentWeightedMean (retainedQuarterVertices B j) (repairedDegree B j V)
        (fun _ b => quarterProfile B j u b.val) l/F := by
  have hh : parentWeightedMean (retainedQuarterVertices B j) (repairedDegree B j V)
      (fun _ b => quarterProfile B j u b.val) l=
      repairedWeightedMean B j u V l-quarterMean B j u l*F := by
    unfold parentWeightedMean
    simp_rw [quarterProfile_value B j u l,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hflow l]
    have he : (∑ b,repairedDegree B j V l b*u b.val)=repairedWeightedMean B j u V l := by
      unfold repairedDegree repairedWeightedMean
      apply Finset.sum_congr rfl
      intro b _hb
      ring
    rw [he]
    ring
  rw [quarterProfile_value B j u l,hh]
  field_simp
  ring

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.quarterProfileTest_energy
#print axioms KuramotoCore.QuarterRepair.quarterProfile_weighted_representation
