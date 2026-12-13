import TangentIntegral
import NearQuarterParentGeometry

open scoped BigOperators
noncomputable section
namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

theorem av_four (M : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4) (f : Phase n) (q : Fin 4) :
    av M B f=av M (group B j q) f+av M (group B j (q+1)) f+
      av M (group B j (q+2)) f+av M (group B j (q+3)) f := by
  rw [← av_groups M B j f,sum_fin_four_shift _ q]

theorem av_le_mass {M : ℝ} (hM : 0<M) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (q : Fin 4) (i : Fin n) :
    av M (group B j q) (fun v=>closedEdge G i v)≤masses M B j q :=
  div_le_div_of_nonneg_right (closedEdge_capacity G _ i) hM.le

theorem av_group_le {M : ℝ} (hM : 0<M) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (q : Fin 4) (f : Phase n) (hf : ∀i∈B,0≤f i) :
    av M (group B j q) f≤av M B f := by
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i hi _=>hf i hi)) hM.le

theorem masses_sum {M : ℝ} (hM : 0<M) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (hn : (B.card:ℝ)=(3+d)*M) : (∑q,masses M B j q)=3+d := by
  simp only [masses,← Finset.sum_div,group_card_sum,hn,mul_div_cancel_right₀ _ hM.ne']

theorem masses_nonneg {M : ℝ} (hM : 0<M) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (q : Fin 4) : 0≤masses M B j q := div_nonneg (Nat.cast_nonneg _) hM.le

theorem external_nonneg {M : ℝ} (hM : 0<M) (B : Finset (Fin n)) :
    0≤externalMass M B := div_nonneg (Nat.cast_nonneg _) hM.le

theorem oppRow_nonneg {M : ℝ} (hM : 0<M) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (i : Fin n) : 0≤oppRow M G B j i :=
  av_nonneg hM (fun _ _=>closedEdge_nonneg G _ _)

theorem oppMass_nonneg {M : ℝ} (hM : 0<M) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4) :
    0≤oppMass M G B j :=
  div_nonneg (av_nonneg hM (fun _ _=>oppRow_nonneg hM G B j _)) (by norm_num)

theorem oppRow_group {M : ℝ} (hM : 0<M) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (q : Fin 4) :
    av M (group B j q) (oppRow M G B j)≤2*oppMass M G B j := by
  have hh := av_group_le hM B j q (oppRow M G B j) (fun _ _=>oppRow_nonneg hM G B j _)
  unfold oppMass
  linarith only [hh]

theorem square_total_nonneg {M : ℝ} (hM : 0<M) (B : Finset (Fin n)) (t : Phase n) :
    0≤total M B t 2 := av_nonneg hM (fun _ _=>sq_nonneg _)

theorem square_mom_nonneg {M : ℝ} (hM : 0<M) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (t : Phase n) (q : Fin 4) :
    0≤mom M B j t 2 q := av_nonneg hM (fun _ _=>sq_nonneg _)

theorem square_mom_adj {M : ℝ} (hM : 0<M) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (t : Phase n) (q : Fin 4) :
    mom M B j t 2 q+mom M B j t 2 (q+1)≤total M B t 2 := by
  have h := mom_sum M B j t 2
  rw [sum_fin_four_shift _ q] at h
  linarith only [h,square_mom_nonneg hM B j t (q+2),square_mom_nonneg hM B j t (q+3)]

def contact (M : ℝ) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4) (p q : Fin 4) : ℝ :=
  av M (group B j p) (fun i=>av M (group B j q) (fun v=>closedEdge G i v))

def current (M : ℝ) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (t : Phase n) (p q : Fin 4) : ℝ :=
  av M (group B j p) (fun i=>av M (group B j q) (fun v=>closedEdge G i v*Real.cos (t i-t v)))

theorem contact_symm (M : ℝ) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4) (p q : Fin 4) :
    contact M G B j p q=contact M G B j q p := by
  unfold contact
  rw [av_swap M _ _ (fun i v=>closedEdge G i v)]
  exact av_congr (fun _ _=>av_congr (fun _ _=>closedEdge_symm G _ _))

theorem current_symm (M : ℝ) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (t : Phase n) (p q : Fin 4) :
    current M G B j t p q=current M G B j t q p := by
  unfold current
  rw [av_swap M _ _ (fun i v=>closedEdge G i v*Real.cos (t i-t v))]
  apply av_congr
  intro i _
  apply av_congr
  intro v _
  rw [closedEdge_symm G v i,← neg_sub (t i) (t v),Real.cos_neg]

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.current_symm
