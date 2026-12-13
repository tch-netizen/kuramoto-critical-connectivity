import ProjectiveDihedralMaxima

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.Projective

open QuarterCenter ProjectiveMoments

theorem nonsynchronous_rotatePhase {n : ℕ} {θ : Phase n} (hns : ¬Synchronous θ)
    (φ : ℝ) (q : Fin 4) : ¬Synchronous (rotatePhase θ φ q) := by
  intro hh
  apply hns
  intro i l
  obtain ⟨k,hk⟩ := hh i l
  refine ⟨k,?_⟩
  dsimp [rotatePhase] at hk
  linarith only [hk]

theorem nonsynchronous_phase_neg {n : ℕ} {θ : Phase n} (hns : ¬Synchronous θ) :
    ¬Synchronous (fun i=>-θ i) := by
  intro hh
  apply hns
  intro i l
  obtain ⟨k,hk⟩ := hh i l
  refine ⟨-k,?_⟩
  dsimp only at hk
  push_cast
  nlinarith only [hk]

/-- A quarter rotation and, when necessary, reflection choose the actual B20
representative. The phase remains an ordinary nonsynchronous local minimum;
no averaging, symmetry restriction, or relaxed moment realization is used. -/
theorem localMinimum_quarter_representative {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ) (φ : ℝ) (j : Fin n → Fin 4)
    (hmax : ∀ σ,Y θ σ≤Y θ φ)
    (hselected : ∀ i,Real.cos (offset θ φ j i)=c θ φ i)
    (hcenter : (∑ r,groupMoment j (c θ φ) (coordinate θ φ j) r 1)=0) :
    ∃ (ψ : Phase n) (l : Fin n → Fin 4),IsLocalMinimum G ψ ∧ ¬Synchronous ψ ∧
      (∀ σ,Y ψ σ≤Y ψ 0) ∧
      (∀ i,Real.cos (offset ψ 0 l i)=c ψ 0 i) ∧
      (∑ r,groupMoment l (c ψ 0) (coordinate ψ 0 l) r 1)=0 ∧
      V ψ 0=V θ φ ∧
      (∀ r,groupMoment l (c ψ 0) (coordinate ψ 0 l) r 2≤
        groupMoment l (c ψ 0) (coordinate ψ 0 l) 0 2) ∧
      groupMoment l (c ψ 0) (coordinate ψ 0 l) 3 2≤
        groupMoment l (c ψ 0) (coordinate ψ 0 l) 1 2 := by
  let B := fun r=>groupMoment j (c θ φ) (coordinate θ φ j) r 2
  obtain ⟨q,_,hq⟩ := Finset.exists_max_image Finset.univ B
    (show (Finset.univ : Finset (Fin 4)).Nonempty from ⟨0,Finset.mem_univ 0⟩)
  let ψ := rotatePhase θ φ q
  let l := rotateLabel j q
  let D := fun r=>groupMoment l (c ψ 0) (coordinate ψ 0 l) r 2
  have hψ := localMinimum_rotatePhase G h φ q
  have hnψ := nonsynchronous_rotatePhase hns φ q
  have hmψ := rotate_maximizer θ φ q hmax
  have hsψ (i : Fin n) : Real.cos (offset ψ 0 l i)=c ψ 0 i := by
    rw [rotate_offset_cos,rotate_c]
    exact hselected i
  have hcψ := rotate_centered θ φ j q hcenter
  have hvψ := rotate_variance θ φ q
  have hD (r : Fin 4) : D r≤D 0 := by
    change groupMoment (rotateLabel j q) (c (rotatePhase θ φ q) 0)
      (coordinate (rotatePhase θ φ q) 0 (rotateLabel j q)) r 2≤_
    simp only [D,l,ψ,rotate_groupMoment,zero_add]
    exact hq (r+q) (Finset.mem_univ _)
  by_cases h13 : D 3≤D 1
  · exact ⟨ψ,l,hψ,hnψ,hmψ,hsψ,hcψ,hvψ,hD,h13⟩
  · let ψ' : Phase n := fun i=>-ψ i
    let l' : Fin n → Fin 4 := fun i=>-l i
    have hs' (i : Fin n) : Real.cos (offset ψ' 0 l' i)=c ψ' 0 i := by
      rw [reflect_offset_cos,reflect_c]
      exact hsψ i
    have he (r : Fin 4) : groupMoment l' (c ψ' 0) (coordinate ψ' 0 l') r 2=D (-r) := by
      change groupMoment (fun i=>-l i) (c (fun i=>-ψ i) 0)
        (coordinate (fun i=>-ψ i) 0 (fun i=>-l i)) r 2=D (-r)
      rw [reflect_groupMoment]
      norm_num [D]
    refine ⟨ψ',l',localMinimum_phase_neg G hψ,nonsynchronous_phase_neg hnψ,
      reflect_maximizer ψ hmψ,hs',reflect_centered ψ l hcψ,?_,?_,?_⟩
    · exact (reflect_variance ψ).trans hvψ
    · intro r
      rw [he r,he 0,neg_zero]
      exact hD (-r)
    · rw [he 3,he 1]
      have h31 : -(3:Fin 4)=1 := by decide
      have h13' : -(1:Fin 4)=3 := by decide
      rw [h31,h13']
      exact (lt_of_not_ge h13).le

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.localMinimum_quarter_representative
