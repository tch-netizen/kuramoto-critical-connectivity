import TinyMainGraphDefs
import TinyTrialDecomposition

open scoped BigOperators

namespace KuramotoCore.Round12.TinyTrial

private theorem coefficient_identity (a b : Fin 4) (v : ℝ) :
    (if a=b then 3*v^2 else if adjacent a b then -2*v^2 else -3) =
      3*(if a=b then v^2 else 0)-2*(if adjacent a b then v^2 else 0)-
        3*(if b=a+2 then (1:ℝ) else 0) := by
  fin_cases a <;> fin_cases b <;> norm_num [adjacent,Fin.add_def,Fin.ext_iff]

theorem multiplier_boundary_identity {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (t : Phase n) :
    (∑ a ∈ B, ∑ b ∈ B, edge G a b*
      (2*(QuarterTrial.multiplier (t a)-QuarterTrial.multiplier (t b))*Real.sin (θ a-θ b))) =
      -boundary G θ B t := by
  classical
  let g := fun a => QuarterTrial.multiplier (t a)
  let T := ∑ a ∈ B, ∑ b ∈ B, edge G a b*g a*Real.sin (θ a-θ b)
  let U := ∑ a ∈ B, ∑ b ∈ B, edge G a b*g b*Real.sin (θ a-θ b)
  let C := ∑ a ∈ B, ∑ e ∈ outside B, edge G a e*g a*Real.sin (θ a-θ e)
  have hs (a b : Fin n) : Real.sin (θ b-θ a) = -Real.sin (θ a-θ b) := by
    rw [show θ b-θ a=-(θ a-θ b) by ring,Real.sin_neg]
  have hU : U = -T := by
    dsimp [U,T]
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    rw [edge_symm G b a,hs a b]
    ring
  have hstat (a : Fin n) : (∑ b, edge G a b*Real.sin (θ a-θ b))=0 := by
    simpa [edge] using (localMinimum_vertex_conditions G h a).1
  have hrow (a : Fin n) : (∑ b ∈ B, edge G a b*g a*Real.sin (θ a-θ b))+
      (∑ e ∈ outside B, edge G a e*g a*Real.sin (θ a-θ e))=0 := by
    have he := Finset.sum_add_sum_compl B (fun b => edge G a b*g a*Real.sin (θ a-θ b))
    have hx : (∑ b, edge G a b*g a*Real.sin (θ a-θ b))=
        g a*(∑ b, edge G a b*Real.sin (θ a-θ b)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      ring
    rw [hx,hstat,mul_zero] at he
    simpa only [outside,Finset.compl_eq_univ_sdiff] using he
  have hTC : T+C=0 := by
    dsimp [T,C]
    rw [← Finset.sum_add_distrib]
    simp only [hrow,Finset.sum_const_zero]
  have he : (∑ a ∈ B, ∑ b ∈ B, edge G a b*
      (2*(QuarterTrial.multiplier (t a)-QuarterTrial.multiplier (t b))*Real.sin (θ a-θ b)))=
      2*T-2*U := by
    dsimp [T,U,g]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    ring
  have hC : boundary G θ B t=4*C := rfl
  rw [he,hU,hC]
  linarith only [hTC]

theorem mainForm_aggregate_bound {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (t : Phase n)
    (hθ : ∀ a, θ a=α+QuarterSupport.angle (j a)+t a+(2*Real.pi)*(m a:ℝ))
    (ht : ∀ a∈B, |t a| ≤ 1/50) :
    mainForm G θ B j t ≤ 3*sameSquares B j t-2*edgeAdjacentSquares G B j t-
      3*oppositeCount G B j+boundary G θ B t+(1/25)*(n:ℝ)*variance B t := by
  classical
  have hp (a b : Fin n) (ha : a∈B) (hb : b∈B) :
      edge G a b*(Real.cos (θ a-θ b)*QuarterTrial.pairSquare (j a) (j b) (t a) (t b) 1+
        2*(QuarterTrial.multiplier (t a)-QuarterTrial.multiplier (t b))*Real.sin (θ a-θ b)) ≤
      3*(if j a=j b then (t a-t b)^2 else 0)-
        2*(if adjacent (j a) (j b) then edge G a b*(t a-t b)^2 else 0)-
        3*(if j b=j a+2 then edge G a b else 0)+(1/50)*((t a)^2+(t b)^2) := by
    have hh := mul_le_mul_of_nonneg_left
      (actual_corrected_pair_upper θ α j m t hθ a b (ht a ha) (ht b hb)) (edge_nonneg G a b)
    rw [coefficient_identity] at hh
    have hsamecoef : edge G a b*(if j a=j b then (t a-t b)^2 else 0) ≤
        (if j a=j b then (t a-t b)^2 else 0) := by
      apply mul_le_of_le_one_left
      · split_ifs <;> positivity
      · exact edge_le_one G a b
    have herr := mul_le_mul_of_nonneg_right (edge_le_one G a b)
      (by positivity : 0 ≤ (1/50:ℝ)*((t a)^2+(t b)^2))
    split_ifs at hh hsamecoef ⊢ <;>
      nlinarith only [hh,hsamecoef,herr]
  have hsum := Finset.sum_le_sum (s:=B) (fun a ha =>
    Finset.sum_le_sum (s:=B) (fun b hb => hp a b ha hb))
  have hl : (∑ a ∈ B, ∑ b ∈ B, edge G a b*
      (Real.cos (θ a-θ b)*QuarterTrial.pairSquare (j a) (j b) (t a) (t b) 1+
        2*(QuarterTrial.multiplier (t a)-QuarterTrial.multiplier (t b))*Real.sin (θ a-θ b))) =
      mainForm G θ B j t-boundary G θ B t := by
    simp only [mul_add,Finset.sum_add_distrib]
    rw [multiplier_boundary_identity G h B t]
    unfold mainForm
    ring
  have hr : (∑ a ∈ B, ∑ b ∈ B,
      (3*(if j a=j b then (t a-t b)^2 else 0)-
        2*(if adjacent (j a) (j b) then edge G a b*(t a-t b)^2 else 0)-
        3*(if j b=j a+2 then edge G a b else 0)+(1/50)*((t a)^2+(t b)^2))) =
      3*sameSquares B j t-2*edgeAdjacentSquares G B j t-3*oppositeCount G B j+
        (1/25)*(B.card:ℝ)*variance B t := by
    unfold sameSquares edgeAdjacentSquares oppositeCount variance
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul]
    simp only [← Finset.mul_sum]
    ring
  rw [hl,hr] at hsum
  have hc : (B.card:ℝ) ≤ (n:ℝ) := by
    exact_mod_cast (show B.card ≤ n by simpa using Finset.card_le_univ B)
  have hV : 0 ≤ variance B t := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have he := mul_le_mul_of_nonneg_right hc hV
  linarith only [hsum,he]

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.multiplier_boundary_identity
#print axioms KuramotoCore.Round12.TinyTrial.mainForm_aggregate_bound
