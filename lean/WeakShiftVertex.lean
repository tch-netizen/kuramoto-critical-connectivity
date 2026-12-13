import WeakShiftRadius
import S7CriticalDual
import TinyCentering

open scoped BigOperators
namespace KuramotoCore.QuarterKernel
open Round12.TinyTrial

def weakShiftSmall (s : Fin 3) : Fin 4 := if s=2 then 2 else 3

theorem weakShift_vertex (s : Fin 3) (i : Fin 4) :
    RootMassGeometry.massVertices s 2 i=
      (if i=weakShiftSmall s then criticalD else 1)/(3+criticalD) := by
  have hd : OrderedMass.deficitVertex s 2 i=
      if i=weakShiftSmall s then (2/5:ℝ) else 1/5 := by
    fin_cases s <;> fin_cases i <;> rfl
  have hμ : S7Explicit.mu0=(1+2*criticalD)/(3+criticalD) := by
    have hp := S7Explicit.canonicalQ_spec.1
    unfold S7Explicit.mu0 S7Algebra.candidateValue criticalD
    field_simp
    ring
  have hu : 0<3+criticalD := by linarith only [critical_ranges.1]
  rw [RootMassGeometry.mass_vertices_eq,OrderedMass.massVertex,hd,hμ]
  split <;> field_simp <;> ring

theorem weakShift_fraction {n : ℕ} (hn : 0<n)
    (B R : Finset (Fin n)) (j : Fin n→Fin 4) (hRB : R⊆B)
    (hbad : ((outside R).card:ℝ)≤3*weakShiftRadius*(n:ℝ)) (i : Fin 4) :
    |((group B j i).card:ℝ)/(B.card:ℝ)-((group R j i).card:ℝ)/(R.card:ℝ)|≤
      6*weakShiftRadius := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hc : ((outside R).card:ℝ)+(R.card:ℝ)=n := by exact_mod_cast outside_card_add R
  have hRB' : (R.card:ℝ)≤B.card := by exact_mod_cast Finset.card_le_card hRB
  have hB' : (B.card:ℝ)≤n := by
    exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
  have hsmall := mul_le_mul_of_nonneg_right weakShiftRadius_tiny hnR.le
  have hR : (n:ℝ)/2≤(R.card:ℝ) := by linarith only [hsmall,hbad,hc,hnR]
  have hr : (0:ℝ)<R.card := by linarith only [hR,hnR]
  have hb := hr.trans_le hRB'
  let X := ((group R j i).card:ℝ)/(R.card:ℝ)
  have hX : 0≤X := by dsimp [X]; positivity
  have hX1 : X≤1 := by
    apply (div_le_iff₀ hr).mpr
    rw [one_mul]
    exact_mod_cast Finset.card_filter_le R (fun a => j a=i)
  have hXr : X*(R.card:ℝ)=((group R j i).card:ℝ) := div_mul_cancel₀ _ (ne_of_gt hr)
  have hmono : ((group R j i).card:ℝ)≤((group B j i).card:ℝ) := by
    exact_mod_cast Finset.card_le_card (show group R j i⊆group B j i from
      fun a ha=>Finset.mem_filter.mpr ⟨hRB (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩)
  have hinc : ((group B j i).card:ℝ)≤((group R j i).card:ℝ)+((outside R).card:ℝ) := by
    exact_mod_cast ((group_card_compare B j i).2.trans (group_card_compare R j i).1)
  have hE := mul_le_mul_of_nonneg_left (hR.trans hRB') weakShiftRadius_pos.le
  change |((group B j i).card:ℝ)/(B.card:ℝ)-X|≤_
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀ hb]
    linarith only [hinc,hXr,mul_le_mul_of_nonneg_left hRB' hX,hE,hbad]
  · rw [sub_le_comm,le_div_iff₀ hb]
    have hh := mul_le_mul_of_nonneg_right hX1 (sub_nonneg.mpr hRB')
    linarith only [hh,hXr,hmono,hB',hc,hE,hbad]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.weakShift_vertex
#print axioms KuramotoCore.QuarterKernel.weakShift_fraction
