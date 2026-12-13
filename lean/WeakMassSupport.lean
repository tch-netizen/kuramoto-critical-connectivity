import WeakMassCount

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray
open TinyTrial

theorem weak_single_projection {n : ℕ} (θ : Phase n) (α : ℝ)
    (C : Finset (Fin n)) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hsmall : ε≤1/48000) (hu : ∀ i∈C,|u i|≤ε)
    (hbad : ((outside C).card : ℝ)≤3*ε*(n : ℝ))
    (l : Fin 4) (hl : ∀ i∈C,j i=l) :
    (1/2:ℝ)*(n:ℝ)≤∑ i,Real.cos (θ i-(α+QuarterSupport.angle l)) := by
  let f := fun i => Real.cos (θ i-(α+QuarterSupport.angle l))
  have hp (a : Fin n) (ha : a∈C) : 3/4≤f a := by
    have he : θ a-(α+QuarterSupport.angle l)=u a+(m a : ℝ)*(2*Real.pi) := by
      rw [hθ a,hl a ha]
      ring
    dsimp [f]
    rw [he,Real.cos_add_int_mul_two_pi]
    have hc := QuarterOffsets.cos_difference_le (u a) 0
    simp only [Real.cos_zero,sub_zero] at hc
    linarith only [(abs_le.mp (hc.trans (hu a ha))).1,hsmall]
  have hh := Finset.sum_le_sum (s:=C) hp
  have hout := Finset.sum_le_sum (s:=outside C) (f:=fun _=>(-1:ℝ)) (g:=f)
    (fun _ _ => Real.neg_one_le_cos _)
  simp only [Finset.sum_const,nsmul_eq_mul] at hh hout
  have hc : ((outside C).card : ℝ)+(C.card : ℝ)=(n : ℝ) := by exact_mod_cast outside_card_add C
  change _≤∑ i,f i
  have hεn := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg n : (0:ℝ)≤_)
  nlinarith only [hh,hout,hc,hbad,hεn,sum_main_add_outside C f,(Nat.cast_nonneg n : (0:ℝ)≤_)]

theorem weak_single_synchronous {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ)
    (C : Finset (Fin n)) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ))
    (μ ε : ℝ) (hμ : 69/100≤μ) (hsmall : ε≤1/48000) (hu : ∀ i∈C,|u i|≤ε)
    (hdegree : ∀ i,μ*(n : ℝ)≤(G.degree i : ℝ)+1)
    (hbad : ((outside C).card : ℝ)≤3*ε*(n : ℝ))
    (l : Fin 4) (hl : ∀ i∈C,j i=l) : Synchronous θ := by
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
  have hproj := weak_single_projection θ α C j m u hθ ε hsmall hu hbad l hl
  have hnorm := rotated_projection_sq_le_order θ (α+QuarterSupport.angle l)
  have hsq := mul_self_le_mul_self (show (0 : ℝ)≤(1/2)*(n : ℝ) by positivity) hproj
  have hr : q^2<orderNormSq θ := by
    dsimp [q]
    nlinarith only [hnorm,hsq,sq_pos_of_pos hnR]
  have hp := positive_projection_of_disk_bound G h q hq hmiss hr
  exact synchronous_of_positive_projection G hpre θ (cosOrder θ) (sinOrder θ)
    hp (fun a => (localMinimum_vertex_conditions G h a).1)

theorem weak_balance {n : ℕ} (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    (C : Finset (Fin n)) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ))
    (ε : ℝ) (hε : 0<ε) (hu : ∀ i∈C,|u i|≤ε)
    (hbad : ((outside C).card : ℝ)≤3*ε*(n : ℝ)) :
    ∀ i∈C,|mainWeight G C j i (j i+1)-mainWeight G C j i (j i+3)|≤5*ε*(n:ℝ) := by
  intro i hi
  have htor := localMinimum_frozen_torque_bound G h α C j m u hθ i
  have hU := weak_sum_bound C (fun k => |u k|) ε hε.le hu
  have hcard : (C.card:ℝ)≤n := by
    exact_mod_cast (show C.card≤n by simpa using Finset.card_le_univ C)
  have hprod := mul_le_mul hcard (hu i hi) (abs_nonneg _) (Nat.cast_nonneg n)
  nlinarith only [htor,hU,hbad,hprod]

theorem weak_support {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (C : Finset (Fin n)) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ))
    (μ ε : ℝ) (hμ : 6929/10000≤μ) (hsmall : ε≤1/48000) (hu : ∀ i∈C,|u i|≤ε)
    (hdegree : ∀ i,μ*(n : ℝ)≤(G.degree i : ℝ)+1)
    (hop : ∀ i∈C,fullOppositeRow G j i≤ε*(n:ℝ))
    (hbad : ((outside C).card : ℝ)≤3*ε*(n : ℝ))
    (hbal : ∀ i∈C,|mainWeight G C j i (j i+1)-mainWeight G C j i (j i+3)|≤5*ε*(n:ℝ)) :
    ∀ l,∃ i,i∈C ∧ j i=l := by
  rcases nearQuarter_support_dichotomy hn G C j μ ε (by linarith only [hμ,hsmall])
    hdegree hop hbad hbal with hall|hone
  · exact hall
  · obtain ⟨l,hl⟩ := hone
    exact False.elim (hns (weak_single_synchronous hn G h C α j m u hθ μ ε
      (by linarith only [hμ]) hsmall hu hdegree hbad l hl))

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.weak_support
