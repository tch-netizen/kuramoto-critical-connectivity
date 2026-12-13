import StrayWeights

open scoped BigOperators

namespace KuramotoCore.Round12.TinyTrial

theorem mainWeight_torque_identity {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (e : Fin n) (φ : ℝ) :
    Real.sin φ*(mainWeight G B j e 0-mainWeight G B j e 2)-
      Real.cos φ*(mainWeight G B j e 1-mainWeight G B j e 3) =
      ∑ a ∈ B, edge G e a*Real.sin (φ-QuarterSupport.angle (j a)) := by
  have he := sum_mainWeight_mul G B j e (fun l => Real.sin (φ-QuarterSupport.angle l))
  have hf : (∑ l, mainWeight G B j e l*Real.sin (φ-QuarterSupport.angle l)) =
      Real.sin φ*(mainWeight G B j e 0-mainWeight G B j e 2)-
        Real.cos φ*(mainWeight G B j e 1-mainWeight G B j e 3) := by
    simp only [Real.sin_sub,(QuarterSupport.angle_trig _).1,(QuarterSupport.angle_trig _).2]
    norm_num [Fin.sum_univ_succ,QuarterSupport.quarterCos,QuarterSupport.quarterSin]
    change mainWeight G B j e 0*Real.sin φ+
      (-(mainWeight G B j e 1*Real.cos φ)+
        (-(mainWeight G B j e 2*Real.sin φ)+mainWeight G B j e 3*Real.cos φ)) = _
    ring
  rw [hf] at he
  exact he

theorem localMinimum_main_torque_bound {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (t : Phase n)
    (hθ : ∀ a, θ a=α+QuarterSupport.angle (j a)+t a+(2*Real.pi)*(m a : ℝ))
    (e : Fin n) :
    |Real.sin (θ e-α)*(mainWeight G B j e 0-mainWeight G B j e 2)-
      Real.cos (θ e-α)*(mainWeight G B j e 1-mainWeight G B j e 3)| ≤
      (∑ a ∈ B, |t a|)+((outside B).card : ℝ) := by
  classical
  rw [mainWeight_torque_identity]
  let S := ∑ a ∈ B, edge G e a*Real.sin (θ e-θ a)
  let F := ∑ a ∈ outside B, edge G e a*Real.sin (θ e-θ a)
  let D := ∑ a ∈ B, edge G e a*(Real.sin (θ e-α-QuarterSupport.angle (j a))-
    Real.sin (θ e-θ a))
  have hforce : (∑ a, edge G e a*Real.sin (θ e-θ a)) = 0 := by
    have hh := (localMinimum_vertex_conditions G h e).1
    simpa only [edge,ite_mul,one_mul,zero_mul] using hh
  have hSF : S+F=0 := by
    have hh := sum_main_add_outside B (fun a => edge G e a*Real.sin (θ e-θ a))
    rw [hforce] at hh
    exact hh
  have hF : |F| ≤ ((outside B).card : ℝ) := by
    calc
      _ ≤ ∑ a ∈ outside B, |edge G e a*Real.sin (θ e-θ a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ outside B, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        by_cases had : G.Adj e a
        · simpa [edge,had] using Real.abs_sin_le_one (θ e-θ a)
        · simp [edge,had]
      _ = _ := by simp
  have hD : |D| ≤ ∑ a ∈ B, |t a| := by
    calc
      _ ≤ ∑ a ∈ B, |edge G e a*(Real.sin (θ e-α-QuarterSupport.angle (j a))-
          Real.sin (θ e-θ a))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ B, |t a| := by
        apply Finset.sum_le_sum
        intro a ha
        by_cases had : G.Adj e a
        · simp only [edge,had,if_true,one_mul,phase_sin_main θ α j m t hθ e a]
          have hh := sin_difference_le (θ e-α-QuarterSupport.angle (j a))
            (θ e-α-QuarterSupport.angle (j a)-t a)
          simpa only [show θ e-α-QuarterSupport.angle (j a)-
            (θ e-α-QuarterSupport.angle (j a)-t a)=t a by ring] using hh
        · simp only [edge,had,if_false,zero_mul,abs_zero]
          exact abs_nonneg _
  have hSD : (∑ a ∈ B, edge G e a*Real.sin (θ e-α-QuarterSupport.angle (j a))) = S+D := by
    dsimp [S,D]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [hSD,show S = -F by linarith only [hSF]]
  have hh := abs_add (-F) D
  rw [abs_neg] at hh
  linarith only [hh,hF,hD]

theorem main_idealCost_le {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ) (α : ℝ) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (t : Phase n)
    (hθ : ∀ a, θ a=α+QuarterSupport.angle (j a)+t a+(2*Real.pi)*(m a : ℝ))
    (hmass : ∀ l, ((group B j l).card : ℝ) ≤ (251/1000)*(n : ℝ))
    (hdegree : ∀ e, (749/1000)*(n : ℝ) ≤ (G.degree e : ℝ))
    (hb : ((outside B).card : ℝ) ≤ (1/1000)*(n : ℝ)) (e : Fin n) :
    StrayIdealRow.idealCost (mainWeight G B j e)
      (Real.cos (θ e-α)) (Real.sin (θ e-α)) ≤
      -(6/100)*(n : ℝ)*min (Real.cos (θ e-α)^2) (Real.sin (θ e-α)^2)+
        4*((∑ a ∈ B, |t a|)+((outside B).card : ℝ)) := by
  apply StrayIdealRow.idealCost_le
  · exact Nat.cast_nonneg _
  · nlinarith only [Real.sin_sq_add_cos_sq (θ e-α)]
  · exact add_nonneg (Finset.sum_nonneg (fun a _ => abs_nonneg _)) (Nat.cast_nonneg _)
  · exact mainWeight_nonneg G B j e
  · intro l
    exact (mainWeight_le_group_card G B j e l).trans (hmass l)
  · have hh := mainWeight_total_ge_degree_sub_outside G B j e
    linarith only [hh,hdegree e,hb]
  · exact localMinimum_main_torque_bound G h α B j m t hθ e

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.localMinimum_main_torque_bound
#print axioms KuramotoCore.Round12.TinyTrial.main_idealCost_le
