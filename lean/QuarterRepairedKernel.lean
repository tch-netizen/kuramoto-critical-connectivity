import QuarterRepairedCoupling

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

noncomputable def repairedKernel {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (a b : Fin n) : ℝ :=
  if ha : a∈B then if hb : b∈B then
    if hn : j b=j a+1 then
      V (j a) ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩ ⟨b,Finset.mem_filter.mpr ⟨hb,hn⟩⟩
    else if hp : j a=j b+1 then
      V (j b) ⟨b,Finset.mem_filter.mpr ⟨hb,rfl⟩⟩ ⟨a,Finset.mem_filter.mpr ⟨ha,hp⟩⟩
    else edge G a b
  else 0 else 0

theorem quarter_next_not_reverse (a b : Fin 4) (h : b=a+1) : a≠b+1 := by
  fin_cases a <;> fin_cases b <;> norm_num [Fin.add_def,Fin.ext_iff] at *

theorem repairedKernel_outside {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (a b : Fin n) (hb : b∉B) : repairedKernel G B j V a b=0 := by
  classical
  by_cases ha : a∈B <;> simp [repairedKernel,ha,hb]

theorem repairedKernel_symm {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (a b : Fin n) : repairedKernel G B j V a b=repairedKernel G B j V b a := by
  classical
  by_cases ha : a∈B
  · by_cases hb : b∈B
    · by_cases hn : j b=j a+1
      · have hp := quarter_next_not_reverse (j a) (j b) hn
        simp only [repairedKernel,dif_pos ha,dif_pos hb,dif_pos hn,dif_neg hp]
      · by_cases hp : j a=j b+1
        · simp only [repairedKernel,dif_pos ha,dif_pos hb,dif_neg hn,dif_pos hp]
        · simp [repairedKernel,ha,hb,hn,hp,edge_symm G a b]
    · simp [repairedKernel,ha,hb]
  · simp [repairedKernel,ha]

theorem repairedKernel_bounds {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (ε : ℝ) (hε : 0≤ε)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (hV : ∀ l a b,0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
      (1-48000*ε)*edge G a.val b.val≤V l a b)
    (a b : Fin n) (ha : a∈B) (hb : b∈B) :
    0≤repairedKernel G B j V a b ∧ repairedKernel G B j V a b≤edge G a b ∧
      (1-48000*ε)*edge G a b≤repairedKernel G B j V a b := by
  classical
  unfold repairedKernel
  simp only [dif_pos ha,dif_pos hb]
  split_ifs with hn hp
  · exact hV _ _ _
  · simpa only [edge_symm G b a] using hV (j b)
      ⟨b,Finset.mem_filter.mpr ⟨hb,rfl⟩⟩ ⟨a,Finset.mem_filter.mpr ⟨ha,hp⟩⟩
  · refine ⟨edge_nonneg G a b,le_rfl,?_⟩
    have hh := mul_nonneg hε (edge_nonneg G a b)
    nlinarith only [hh]

theorem repairedKernel_forward {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (l : Fin 4) (a : retainedQuarterVertices B j l) (b : retainedQuarterVertices B j (l+1)) :
    repairedKernel G B j V a.val b.val=V l a b := by
  classical
  have ha := Finset.mem_filter.mp a.property
  have hb := Finset.mem_filter.mp b.property
  have hn : j b.val=j a.val+1 := by rw [ha.2,hb.2]
  unfold repairedKernel
  simp only [dif_pos ha.1,dif_pos hb.1,dif_pos hn]
  rcases a with ⟨a,ha'⟩
  rcases b with ⟨b,hb'⟩
  dsimp only at *
  obtain ⟨_,hja⟩ := Finset.mem_filter.mp ha'
  subst l
  rfl

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.repairedKernel_symm
#print axioms KuramotoCore.QuarterRepair.repairedKernel_forward
