import WeakStrayVariance
import NearMuZeroRepair

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray
open TinyTrial PhysicalDual

theorem weighted_opposite_pair (i j : Fin 4) (d a b : ℝ)
    (hc : 1/2≤Real.cos d) (ha : 1/4≤a) (hb : 1/4≤b) :
    let c := QuarterSupport.pairCos i j*Real.cos d-QuarterSupport.pairSin i j*Real.sin d
    a*(c*(QuarterSupport.quarterCos i-QuarterSupport.quarterCos j)^2)+
      b*(c*(QuarterSupport.quarterSin i-QuarterSupport.quarterSin j)^2)+
      (1/2:ℝ)*(if j=i+2 then 1 else 0)≤
      (a+b)*(if adjacent i j then c else 0) := by
  have hac := mul_le_mul ha hc (by norm_num) (show 0≤a by linarith only [ha])
  have hbc := mul_le_mul hb hc (by norm_num) (show 0≤b by linarith only [hb])
  fin_cases i <;> fin_cases j <;>
    norm_num [adjacent,QuarterSupport.pairCos,QuarterSupport.pairSin,
      QuarterSupport.quarterCos,QuarterSupport.quarterSin,Fin.add_def] <;>
    (try simp +decide only [ite_true,ite_false]) <;>
    nlinarith only [hac,hbc]

theorem weighted_opposite_sum {n : ℕ} (G : Graph n) (θ : Phase n)
    (B : Finset (Fin n)) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ))
    (hu : ∀ i∈B,|u i|≤1/4) (a b : ℝ) (ha : 1/4≤a) (hb : 1/4≤b) :
    a*restrictedQuadratic G θ B (fun i=>QuarterSupport.quarterCos (j i))+
      b*restrictedQuadratic G θ B (fun i=>QuarterSupport.quarterSin (j i))+
      (1/4:ℝ)*oppositeCount G B j≤(a+b)*restrictedAdjacent G θ B j := by
  have hp (i k : Fin n) (hi : i∈B) (hk : k∈B) :
      a*(Projective.closedEdge G i k*Real.cos (θ i-θ k)*
        (QuarterSupport.quarterCos (j i)-QuarterSupport.quarterCos (j k))^2)+
      b*(Projective.closedEdge G i k*Real.cos (θ i-θ k)*
        (QuarterSupport.quarterSin (j i)-QuarterSupport.quarterSin (j k))^2)+
      (1/2:ℝ)*(if j k=j i+2 then edge G i k else 0)≤
      (a+b)*(if adjacent (j i) (j k) then Projective.closedEdge G i k*Real.cos (θ i-θ k) else 0) := by
    have hd := (abs_sub (u i) (u k)).trans (add_le_add (hu i hi) (hu k hk))
    have hc := QuarterOffsets.cos_difference_le (u i-u k) 0
    simp only [Real.cos_zero,sub_zero] at hc
    have hh := weighted_opposite_pair (j i) (j k) (u i-u k) a b
      (by linarith only [(abs_le.mp hc).1,hd]) ha hb
    dsimp only at hh
    rw [← (pair_trig_of_lifts θ α j m u hθ i k).1] at hh
    have hmul := mul_le_mul_of_nonneg_left hh (Projective.closedEdge_nonneg G i k)
    have he : edge G i k≤Projective.closedEdge G i k := by
      rw [Projective.closedEdge_eq_diag_add]
      split_ifs <;> linarith
    split_ifs at * <;> nlinarith only [hmul,he]
  have hsum := Finset.sum_le_sum (s:=B) (fun i hi => Finset.sum_le_sum (s:=B)
    (fun k hk=>hp i k hi hk))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  unfold restrictedQuadratic restrictedAdjacent oppositeCount
  nlinarith only [hsum]

theorem weighted_opposite_budget {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (α : ℝ)
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ))
    (hu : ∀ i∈B,|u i|≤1/4) (a b : ℝ) (ha : 1/4≤a ∧ a≤1) (hb : 1/4≤b ∧ b≤1) :
    a*restrictedQuadratic G θ B (fun i=>QuarterSupport.quarterCos (j i))+
      b*restrictedQuadratic G θ B (fun i=>QuarterSupport.quarterSin (j i))+
      (1/4:ℝ)*oppositeCount G B j≤
      4*(n:ℝ)*variance B u+2*((outside B).card:ℝ)*(∑ i∈B,|u i|) := by
  have hp := weighted_opposite_sum G θ B α j m u hθ hu a b ha.1 hb.1
  have hq := localMinimum_restricted_adjacent_upper G h B α j m u
    (fun i _ => hθ i) (1/4) (by norm_num) (by norm_num) hu
  have hSS := restricted_same_le_half_pair G B j u
  have hPP := restricted_pair_energy_bound B u
  have hV : 0≤variance B u := Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hE : 0≤(n:ℝ)*variance B u := by positivity
  have hU : 0≤∑ i∈B,|u i| := Finset.sum_nonneg (fun i _=>abs_nonneg _)
  have hR : restrictedAdjacent G θ B j≤2*(n:ℝ)*variance B u+
      ((outside B).card:ℝ)*(∑ i∈B,|u i|) := by nlinarith only [hq,hSS,hPP,hE]
  refine hp.trans ?_
  have hsum : a+b≤2 := by linarith only [ha.2,hb.2]
  have hmul := mul_le_mul_of_nonneg_left hR (show 0≤a+b by linarith only [ha.1,hb.1])
  have hscale := mul_le_mul_of_nonneg_right hsum
    (show 0≤2*(n:ℝ)*variance B u+((outside B).card:ℝ)*(∑ i∈B,|u i|) by positivity)
  nlinarith only [hmul,hscale]

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.weighted_opposite_budget
