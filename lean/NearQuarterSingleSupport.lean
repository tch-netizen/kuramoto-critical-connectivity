import NearQuarterBoundary
import MissingDisk
import DenseConnectivity

open scoped BigOperators

namespace KuramotoCore.Round12.TinyTrial

theorem rotated_projection_sq_le_order {n : ℕ} (θ : Phase n) (β : ℝ) :
    (∑ a,Real.cos (θ a-β))^2≤orderNormSq θ := by
  have he : (∑ a,Real.cos (θ a-β))=cosOrder θ*Real.cos β+sinOrder θ*Real.sin β := by
    simp only [Real.cos_sub,Finset.sum_add_distrib,← Finset.sum_mul,cosOrder,sinOrder]
  rw [he]
  have hid : (cosOrder θ*Real.cos β+sinOrder θ*Real.sin β)^2+
      (cosOrder θ*Real.sin β-sinOrder θ*Real.cos β)^2=
      orderNormSq θ*(Real.sin β^2+Real.cos β^2) := by
    unfold orderNormSq
    ring
  rw [Real.sin_sq_add_cos_sq,mul_one] at hid
  nlinarith only [hid,sq_nonneg (cosOrder θ*Real.sin β-sinOrder θ*Real.cos β)]

theorem dense_degree_preconnected {n : ℕ} (hn : 0<n) (G : Graph n) [DecidableRel G.Adj]
    (μ : ℝ) (hμ : 1/2<μ) (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1) :
    G.Preconnected := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨a,ha⟩ := G.exists_minimal_degree_vertex
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hh := mul_lt_mul_of_pos_right hμ hnR
  have hd : (n : ℝ)<2*((G.minDegree : ℝ)+1) := by
    rw [ha]
    nlinarith only [hh,hdegree a]
  apply preconnected_of_minDegree G
  exact_mod_cast hd

theorem single_quarter_projection_lower {n : ℕ} (θ : Phase n) (α : ℝ)
    (B : Finset (Fin n)) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0≤ε) (hu : ∀ a,|u a|≤ε)
    (hbad : ((outside B).card : ℝ)≤3*ε*(n : ℝ))
    (l : Fin 4) (hl : ∀ a∈B,j a=l) :
    (1-7*ε)*(n : ℝ)≤∑ a,Real.cos (θ a-(α+QuarterSupport.angle l)) := by
  have hp (a : Fin n) (ha : a∈B) :
      1-ε≤Real.cos (θ a-(α+QuarterSupport.angle l)) := by
    have he : θ a-(α+QuarterSupport.angle l)=u a+(m a : ℝ)*(2*Real.pi) := by
      rw [hθ a,hl a ha]
      ring
    rw [he,Real.cos_add_int_mul_two_pi]
    have hc := QuarterOffsets.cos_difference_le (u a) 0
    simp only [Real.cos_zero,sub_zero] at hc
    have hh := (abs_le.mp (hc.trans (hu a))).1
    linarith only [hh]
  have hmain : (1-ε)*(B.card : ℝ)≤∑ a ∈ B,Real.cos (θ a-(α+QuarterSupport.angle l)) := by
    calc
      _ = ∑ _a ∈ B,(1-ε) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum hp
  have hout : -((outside B).card : ℝ)≤∑ a ∈ outside B,Real.cos (θ a-(α+QuarterSupport.angle l)) := by
    calc
      _ = ∑ _a ∈ outside B,(-1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun a _ => Real.neg_one_le_cos _)
  have hc : ((outside B).card : ℝ)+(B.card : ℝ)=(n : ℝ) := by exact_mod_cast outside_card_add B
  have hB : (B.card : ℝ)≤n := by
    exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
  have heps := mul_le_mul_of_nonneg_left hB hε
  have hs := sum_main_add_outside B (fun a => Real.cos (θ a-(α+QuarterSupport.angle l)))
  nlinarith only [hmain,hout,hc,hB,heps,hbad,hs]

/-- A retained single-quarter majority is synchronous, using the existing
missing-vector disk theorem. Exceptional vertices are not silently discarded. -/
theorem localMinimum_single_retained_quarter_synchronous {n : ℕ} (hn : 0<n)
    (G : Graph n) [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ)
    (α : ℝ) (B : Finset (Fin n)) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (μ ε : ℝ) (hμ : 347/500≤μ) (hε : 0≤ε) (hsmall : ε≤1/48000)
    (hu : ∀ a,|u a|≤ε)
    (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1)
    (hbad : ((outside B).card : ℝ)≤3*ε*(n : ℝ))
    (l : Fin 4) (hl : ∀ a∈B,j a=l) : Synchronous θ := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hpre := dense_degree_preconnected hn G μ (by linarith only [hμ]) hdegree
  let q : ℝ := (31/100)*(n : ℝ)
  have hq : 0≤q := by dsimp [q]; positivity
  have hmiss : ∀ a,missingCount G a≤q := by
    intro a
    have hd := degree_add_missingCount G a
    have hm := mul_le_mul_of_nonneg_right hμ hnR.le
    dsimp [q]
    nlinarith only [hd,hdegree a,hm]
  have hproj := single_quarter_projection_lower θ α B j m u hθ ε hε hu hbad l hl
  have hnorm := rotated_projection_sq_le_order θ (α+QuarterSupport.angle l)
  have heps := mul_le_mul_of_nonneg_right hsmall hnR.le
  have hprojlo : (9/10)*(n : ℝ)≤∑ a,Real.cos (θ a-(α+QuarterSupport.angle l)) := by
    nlinarith only [hproj,heps]
  have hprojpos : 0≤∑ a,Real.cos (θ a-(α+QuarterSupport.angle l)) :=
    (by positivity : (0 : ℝ)≤(9/10)*(n : ℝ)).trans hprojlo
  have hsq := mul_self_le_mul_self (show (0 : ℝ)≤(9/10)*(n : ℝ) by positivity) hprojlo
  have hr : q^2<orderNormSq θ := by
    dsimp [q]
    nlinarith only [hnorm,hsq,sq_pos_of_pos hnR]
  have hp := positive_projection_of_disk_bound G h q hq hmiss hr
  exact synchronous_of_positive_projection G hpre θ (cosOrder θ) (sinOrder θ)
    hp (fun a => (localMinimum_vertex_conditions G h a).1)

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.localMinimum_single_retained_quarter_synchronous
