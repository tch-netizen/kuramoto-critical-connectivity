import FiniteTransport

open scoped BigOperators

noncomputable section

namespace KuramotoCore.QuarterRepair

def columnOverlap {m n : ℕ} (W : Fin m → Fin n → ℝ) (j k : Fin n) : ℝ :=
  ∑ i,min (W i j) (W i k)

theorem columnOverlap_lower {m n : ℕ} (W : Fin m → Fin n → ℝ) (a : ℝ)
    (hW : ∀ i j,W i j≤1) (hcol : ∀ j,a≤∑ i,W i j) (j k : Fin n) :
    2*a-(m : ℝ)≤columnOverlap W j k := by
  have hp (i : Fin m) : W i j+W i k-1≤min (W i j) (W i k) := by
    apply le_min <;> linarith only [hW i j,hW i k]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hp i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  unfold columnOverlap
  linarith only [hh,hcol j,hcol k]

def overlapRouting {m n : ℕ} (W : Fin m → Fin n → ℝ) (i : Fin m) (j k : Fin n) : ℝ :=
  min (W i j) (W i k)/columnOverlap W j k

theorem overlapRouting_sum {m n : ℕ} (W : Fin m → Fin n → ℝ) (H : ℝ)
    (hH : 0<H) (hover : ∀ j k,H≤columnOverlap W j k) (j k : Fin n) :
    (∑ i,overlapRouting W i j k)=1 := by
  unfold overlapRouting
  rw [← Finset.sum_div]
  change columnOverlap W j k/columnOverlap W j k=1
  exact div_self (ne_of_gt (hH.trans_le (hover j k)))

theorem overlapRouting_bounds {m n : ℕ} (W : Fin m → Fin n → ℝ) (H : ℝ)
    (hH : 0<H) (hW : ∀ i j,0≤W i j) (hover : ∀ j k,H≤columnOverlap W j k)
    (i : Fin m) (j k : Fin n) :
    0≤overlapRouting W i j k ∧ overlapRouting W i j k≤W i j/H ∧
      overlapRouting W i j k≤W i k/H := by
  have hp : 0<columnOverlap W j k := hH.trans_le (hover j k)
  unfold overlapRouting
  refine ⟨div_nonneg (le_min (hW i j) (hW i k)) hp.le,?_,?_⟩
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) hp.le).trans
      (div_le_div_of_nonneg_left (hW i j) hH (hover j k))
  · exact (div_le_div_of_nonneg_right (min_le_right _ _) hp.le).trans
      (div_le_div_of_nonneg_left (hW i k) hH (hover j k))

/-- An explicit finite weighted correction preserves all row sums, repairs a
zero-total column error, and is bounded relative to the original edge weights.
It uses only pairwise column overlap; no integrality or generic LP is needed. -/
theorem column_repair_of_overlap {m n : ℕ} (W : Fin m → Fin n → ℝ) (H : ℝ)
    (hH : 0<H) (hW : ∀ i j,0≤W i j) (hover : ∀ j k,H≤columnOverlap W j k)
    (e : Fin n → ℝ) (he : (∑ j,e j)=0) :
    ∃ Δ : Fin m → Fin n → ℝ,(∀ i,(∑ j,Δ i j)=0) ∧
      (∀ j,(∑ i,Δ i j)= -e j) ∧ (∀ i j,|Δ i j|≤(W i j/H)*|e j|) := by
  obtain ⟨T,hT,herror,habs⟩ := error_transport_exists e he
  have hR := overlapRouting_bounds W H hH hW hover
  refine ⟨transportCorrection (overlapRouting W) T,?_,?_,?_⟩
  · exact transportCorrection_row_zero _ _
  · intro j
    rw [transportCorrection_column _ _ (overlapRouting_sum W H hH hover)]
    linarith only [herror j]
  · intro i j
    have hh := transportCorrection_abs_bound (overlapRouting W) T W H hH hW
      (fun i j k => (hR i j k).1) (fun i j k => (hR i j k).2.1)
      (fun i j k => (hR i j k).2.2) hT i j
    rw [habs j] at hh
    exact hh

theorem column_repair_five_eighths {m n : ℕ} (hm : 0<m)
    (W : Fin m → Fin n → ℝ) (hW0 : ∀ i j,0≤W i j) (hW1 : ∀ i j,W i j≤1)
    (hcol : ∀ j,(5/8 : ℝ)*(m : ℝ)≤∑ i,W i j)
    (e : Fin n → ℝ) (he : (∑ j,e j)=0) :
    ∃ Δ : Fin m → Fin n → ℝ,(∀ i,(∑ j,Δ i j)=0) ∧
      (∀ j,(∑ i,Δ i j)= -e j) ∧ (∀ i j,|Δ i j|≤(4*W i j/(m : ℝ))*|e j|) := by
  have hmR : (0 : ℝ)<m := by exact_mod_cast hm
  have hover : ∀ j k,(m : ℝ)/4≤columnOverlap W j k := by
    intro j k
    have hh := columnOverlap_lower W ((5/8 : ℝ)*(m : ℝ)) hW1 hcol j k
    linarith only [hh]
  obtain ⟨Δ,hr,hc,hb⟩ := column_repair_of_overlap W ((m : ℝ)/4) (by positivity) hW0 hover e he
  refine ⟨Δ,hr,hc,?_⟩
  intro i j
  convert hb i j using 1
  ring

end KuramotoCore.QuarterRepair

end

#print axioms KuramotoCore.QuarterRepair.column_repair_of_overlap
#print axioms KuramotoCore.QuarterRepair.column_repair_five_eighths
