import ResponseGramPSD
import RootResponseControl
import RootResponseGram0
import RootResponseGram1
import RootResponseGram2

open scoped BigOperators
namespace KuramotoCore.QuarterKernel
open RootAlgebraicIntervals

theorem root_cos_vertex_psd_0 (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (v : Fin 4) : Matrix.PosSemidef (RootMass0.cosMatrix q v) := by
  fin_cases v
  · change Matrix.PosSemidef (RootMass0.cosMatrix q 0)
    rw [RootResponseGram0.cos_gram_0]
    exact gramMatrix_posSemidef _
  · change Matrix.PosSemidef (RootMass0.cosMatrix q 1)
    rw [RootResponseGram0.cos_gram_1]
    exact gramMatrix_posSemidef _
  · change Matrix.PosSemidef (RootMass0.cosMatrix q 2)
    rw [RootMass0.Critical.cosMatrix_representation]
    apply rankTwoMatrix_posSemidef
    · exact s0_response0_lead q hq
    · have h := s0_response0_det q hq
      dsimp only [e1,e2,e209,e210,e211,e213,e214] at h ⊢
      nlinarith only [h]
  · change Matrix.PosSemidef (RootMass0.cosMatrix q 3)
    rw [RootResponseGram0.cos_gram_3]
    exact gramMatrix_posSemidef _

theorem root_sin_vertex_psd_0 (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (v : Fin 4) : Matrix.PosSemidef (RootMass0.sinMatrix q v) := by
  fin_cases v
  · change Matrix.PosSemidef (RootMass0.sinMatrix q 0)
    rw [RootResponseGram0.sin_gram_0]
    exact gramMatrix_posSemidef _
  · change Matrix.PosSemidef (RootMass0.sinMatrix q 1)
    rw [RootResponseGram0.sin_gram_1]
    exact gramMatrix_posSemidef _
  · change Matrix.PosSemidef (RootMass0.sinMatrix q 2)
    rw [RootMass0.Critical.sinMatrix_representation]
    apply rankTwoMatrix_posSemidef
    · exact s0_response1_lead q hq
    · have h := s0_response1_det q hq
      dsimp only [e1,e2,e220,e221,e222,e224,e225] at h ⊢
      nlinarith only [h]
  · change Matrix.PosSemidef (RootMass0.sinMatrix q 3)
    rw [RootResponseGram0.sin_gram_3]
    exact gramMatrix_posSemidef _

theorem root_cos_vertex_psd_1 (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (v : Fin 4) : Matrix.PosSemidef (RootMass1.cosMatrix q v) := by
  fin_cases v
  · change Matrix.PosSemidef (RootMass1.cosMatrix q 0)
    rw [RootResponseGram1.cos_gram_0]
    exact gramMatrix_posSemidef _
  · change Matrix.PosSemidef (RootMass1.cosMatrix q 1)
    rw [RootResponseGram1.cos_gram_1]
    exact gramMatrix_posSemidef _
  · change Matrix.PosSemidef (RootMass1.cosMatrix q 2)
    rw [RootMass1.Critical.cosMatrix_representation]
    apply rankTwoMatrix_posSemidef
    · exact s1_response0_lead q hq
    · have h := s1_response0_det q hq
      dsimp only [e1,e2,e1774,e1775,e1776,e1778,e1779] at h ⊢
      nlinarith only [h]
  · change Matrix.PosSemidef (RootMass1.cosMatrix q 3)
    rw [RootResponseGram1.cos_gram_3]
    exact gramMatrix_posSemidef _

theorem root_sin_vertex_psd_1 (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (v : Fin 4) : Matrix.PosSemidef (RootMass1.sinMatrix q v) := by
  fin_cases v
  · change Matrix.PosSemidef (RootMass1.sinMatrix q 0)
    rw [RootResponseGram1.sin_gram_0]
    exact gramMatrix_posSemidef _
  · change Matrix.PosSemidef (RootMass1.sinMatrix q 1)
    rw [RootResponseGram1.sin_gram_1]
    exact gramMatrix_posSemidef _
  · change Matrix.PosSemidef (RootMass1.sinMatrix q 2)
    rw [RootMass1.Critical.sinMatrix_representation]
    apply rankTwoMatrix_posSemidef
    · exact s1_response1_lead q hq
    · have h := s1_response1_det q hq
      dsimp only [e1,e2,e1780,e1781,e1782,e1784,e1785] at h ⊢
      nlinarith only [h]
  · change Matrix.PosSemidef (RootMass1.sinMatrix q 3)
    rw [RootResponseGram1.sin_gram_3]
    exact gramMatrix_posSemidef _

theorem root_cos_vertex_psd_2 (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (v : Fin 4) : Matrix.PosSemidef (RootMass2.cosMatrix q v) := by
  fin_cases v
  · change Matrix.PosSemidef (RootMass2.cosMatrix q 0)
    rw [RootResponseGram2.cos_gram_0]
    exact gramMatrix_posSemidef _
  · change Matrix.PosSemidef (RootMass2.cosMatrix q 1)
    rw [RootResponseGram2.cos_gram_1]
    exact gramMatrix_posSemidef _
  · change Matrix.PosSemidef (RootMass2.cosMatrix q 2)
    rw [RootMass2.Critical.cosMatrix_representation]
    apply rankTwoMatrix_posSemidef
    · exact s2_response0_lead q hq
    · have h := s2_response0_det q hq
      dsimp only [e1,e2,e3121,e3122,e3123,e3125,e3126] at h ⊢
      nlinarith only [h]
  · change Matrix.PosSemidef (RootMass2.cosMatrix q 3)
    rw [RootResponseGram2.cos_gram_3]
    exact gramMatrix_posSemidef _

theorem root_sin_vertex_psd_2 (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (v : Fin 4) : Matrix.PosSemidef (RootMass2.sinMatrix q v) := by
  fin_cases v
  · change Matrix.PosSemidef (RootMass2.sinMatrix q 0)
    rw [RootResponseGram2.sin_gram_0]
    exact gramMatrix_posSemidef _
  · change Matrix.PosSemidef (RootMass2.sinMatrix q 1)
    rw [RootResponseGram2.sin_gram_1]
    exact gramMatrix_posSemidef _
  · change Matrix.PosSemidef (RootMass2.sinMatrix q 2)
    rw [RootMass2.Critical.sinMatrix_representation]
    apply rankTwoMatrix_posSemidef
    · exact s2_response1_lead q hq
    · have h := s2_response1_det q hq
      dsimp only [e1,e2,e3129,e3130,e3131,e3133,e3134] at h ⊢
      nlinarith only [h]
  · change Matrix.PosSemidef (RootMass2.sinMatrix q 3)
    rw [RootResponseGram2.sin_gram_3]
    exact gramMatrix_posSemidef _

namespace RootResponseControl

theorem cos_response_psd (s : Fin 3) (r : Fin 4→ℝ)
    (hr : ∀v,0≤r v) : (cosResponse s r).PosSemidef := by
  fin_cases s
  · exact response_matrix_bary_posSemidef (RootMass0.cosMatrix S7Explicit.canonicalQ) r
      (root_cos_vertex_psd_0 _ RootCriticalAliases.root_box) hr
  · exact response_matrix_bary_posSemidef (RootMass1.cosMatrix S7Explicit.canonicalQ) r
      (root_cos_vertex_psd_1 _ RootCriticalAliases.root_box) hr
  · exact response_matrix_bary_posSemidef (RootMass2.cosMatrix S7Explicit.canonicalQ) r
      (root_cos_vertex_psd_2 _ RootCriticalAliases.root_box) hr

theorem cos_hard_psd (s : Fin 3) (r : Fin 4→ℝ)
    (hr : ∀v,0≤r v) (hs : (∑v,r v)=1) :
    (responseHardMatrix (cosResponse s r)).PosSemidef := by
  apply responseHardMatrix_posSemidef _ (cos_response_psd s r hr)
  have h := cos_leading_bound s r hr hs
  linarith only [h]

theorem sin_response_psd (s : Fin 3) (r : Fin 4→ℝ)
    (hr : ∀v,0≤r v) : (sinResponse s r).PosSemidef := by
  fin_cases s
  · exact response_matrix_bary_posSemidef (RootMass0.sinMatrix S7Explicit.canonicalQ) r
      (root_sin_vertex_psd_0 _ RootCriticalAliases.root_box) hr
  · exact response_matrix_bary_posSemidef (RootMass1.sinMatrix S7Explicit.canonicalQ) r
      (root_sin_vertex_psd_1 _ RootCriticalAliases.root_box) hr
  · exact response_matrix_bary_posSemidef (RootMass2.sinMatrix S7Explicit.canonicalQ) r
      (root_sin_vertex_psd_2 _ RootCriticalAliases.root_box) hr

theorem sin_hard_psd (s : Fin 3) (r : Fin 4→ℝ)
    (hr : ∀v,0≤r v) (hs : (∑v,r v)=1) :
    (responseHardMatrix (sinResponse s r)).PosSemidef := by
  apply responseHardMatrix_posSemidef _ (sin_response_psd s r hr)
  have h := sin_leading_bound s r hr hs
  linarith only [h]

end RootResponseControl
end KuramotoCore.QuarterKernel
#print axioms KuramotoCore.QuarterKernel.RootResponseControl.cos_response_psd
#print axioms KuramotoCore.QuarterKernel.RootResponseControl.sin_hard_psd
