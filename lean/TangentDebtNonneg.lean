import TangentDebtDefs

open scoped BigOperators
noncomputable section

namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

theorem miss_nonneg {M : ℝ} (hM : 0<M) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (i : Fin n) (q : Fin 4) :
    0≤miss M G B j i q :=
  av_nonneg hM (fun v _ => sub_nonneg.mpr (closedEdge_le_one G i v))

theorem missRow_nonneg {M : ℝ} (hM : 0<M) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (i : Fin n) : 0≤missRow M G B j i :=
  add_nonneg (miss_nonneg hM G B j i _) (miss_nonneg hM G B j i _)

theorem miss_eq (M : ℝ) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (i : Fin n) (q : Fin 4) :
    miss M G B j i q = masses M B j q - av M (group B j q) (fun v=>closedEdge G i v) := by
  rw [miss,av_sub,av_const,mul_one,masses]

theorem rowSlack_nonneg {M : ℝ} (hM : 0<M) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (hn : (B.card:ℝ)=(3+d)*M)
    (hdeg : ∀i,1+2*d-externalMass M B ≤ av M B (fun v=>closedEdge G i v))
    (i : Fin n) : 0≤rowSlack M G B j i := by
  have hm := masses_sum hM B j hn
  rw [sum_fin_four_shift _ (j i)] at hm
  have he := hdeg i
  rw [av_four M B j _ (j i)] at he
  rw [rowSlack,D,missRow,miss_eq,miss_eq,
    show oppRow M G B j i = av M (group B j (j i+2)) (fun v=>closedEdge G i v) by rfl]
  linarith only [hm,he,av_le_mass hM G B j (j i) i]

theorem debtPair_nonneg {M : ℝ} (hM : 0<M) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) (p : Fin 4) : 0≤debtPair M G B j t p :=
  av_nonneg hM (fun i _=> av_nonneg hM (fun v _=>
    mul_nonneg (sub_nonneg.mpr (closedEdge_le_one G i v)) (missingDebt_nonneg _ _ _)))

theorem slackTerm_nonneg {M : ℝ} (hM : 0<M) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) (hn : (B.card:ℝ)=(3+d)*M)
    (hdeg : ∀i,1+2*d-externalMass M B ≤ av M B (fun v=>closedEdge G i v)) :
    0≤slackTerm M G B j t :=
  av_nonneg hM (fun i _=>mul_nonneg (rowSlack_nonneg hM G B j hn hdeg i) (sq_nonneg _))

theorem loss_nonneg {M : ℝ} (hM : 0<M) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) (hn : (B.card:ℝ)=(3+d)*M)
    (hdeg : ∀i,1+2*d-externalMass M B ≤ av M B (fun v=>closedEdge G i v)) :
    0≤loss M G B j t :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (oppMass_nonneg hM G B j)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))) (square_mom_nonneg hM B j t 2))
    (slackTerm_nonneg hM G B j t hn hdeg))
    (Finset.sum_nonneg fun p _ => debtPair_nonneg hM G B j t p)

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.rowSlack_nonneg
#print axioms KuramotoCore.QuarterKernel.WeakTangent.loss_nonneg
