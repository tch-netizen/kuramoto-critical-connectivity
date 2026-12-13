import SmallSchurFactor

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc

def LowerGrid (G M : Rates) (r : ℝ) : Prop :=
  (∀i,M i i+4/100+3*r≤G i i) ∧
  ∀i j,i≠j → |G i j-M i j|≤r

theorem correction_lower {G M : Rates} {r : ℝ} (h : LowerGrid G M r) (s : Four) :
    bil M s s + 4/100*sumSq s ≤ bil G s s := by
  have h₁ (i j : Fin 4) :
      s i*M i j*s j+(if i=j then (4/100+4*r)*s i^2 else 0) ≤
        s i*G i j*s j+r/2*s i^2+r/2*s j^2 := by
    split
    · rename_i he
      subst j
      linarith only [mul_le_mul_of_nonneg_right (h.1 i) (sq_nonneg (s i))]
    · rename_i he
      obtain ⟨ha,hb⟩ := abs_le.mp (h.2 i j he)
      have h₂ := mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (s i-s j))
      have h₃ := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (s i+s j))
      linarith only [h₂,h₃]
  have h₂ := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _=>h₁ i j))
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    ←Finset.mul_sum] at h₂
  unfold bil sumSq
  linarith only [h₂]

theorem SchurData.good_of_lower {v : SchurData} {c : SchurGram} {a : AxisData} {r : ℝ}
    (h : v.Square c) (hv : LowerGrid a.base.Gmat v.matrix r) : v.Good a := by
  refine ⟨?_,v.symmetric h⟩
  intro s z
  linarith only [correction_lower hv s,estimate h s z]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.SchurData.good_of_lower
