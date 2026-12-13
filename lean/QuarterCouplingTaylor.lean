import QuarterRepairedDegreeFloor

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

theorem cosine_soft_taylor_error (a b : Fin 4) (d ε : ℝ)
    (hε : 0≤ε) (hsmall : ε≤1/2) (hd : |d|≤2*ε) :
    |(QuarterSupport.pairCos a b*Real.cos d-QuarterSupport.pairSin a b*Real.sin d+
      QuarterSupport.pairSin a b*d)*(QuarterSupport.quarterCos a-QuarterSupport.quarterCos b)|≤
      (if b=a+2 then (2 : ℝ) else 0)+2*ε*|d| := by
  have hs := sine_linear_error_small d ε hε hsmall hd
  have hs1 : |Real.sin d + -d|≤2*ε*|d| := by simpa only [sub_eq_add_neg] using hs
  have hs2 : |-d+Real.sin d|≤2*ε*|d| := by rw [add_comm]; exact hs1
  have hs3 : |-Real.sin d+d|≤2*ε*|d| := by
    rw [show -Real.sin d+d= -(Real.sin d-d) by ring,abs_neg]
    exact hs
  have hs4 : |d+ -Real.sin d|≤2*ε*|d| := by rw [add_comm]; exact hs3
  have hc := Real.abs_cos_le_one d
  have he := mul_nonneg hε (abs_nonneg d)
  fin_cases a <;> fin_cases b <;>
    norm_num [QuarterSupport.pairCos,QuarterSupport.pairSin,
      QuarterSupport.quarterCos,QuarterSupport.quarterSin,Fin.add_def] <;>
    norm_num [← neg_sub,abs_neg,abs_mul,Fin.ext_iff] <;>
    nlinarith only [hs,hs1,hs2,hs3,hs4,hc,he]

theorem sine_soft_taylor_error (a b : Fin 4) (d ε : ℝ)
    (hε : 0≤ε) (hsmall : ε≤1/2) (hd : |d|≤2*ε) :
    |(QuarterSupport.pairCos a b*Real.cos d-QuarterSupport.pairSin a b*Real.sin d+
      QuarterSupport.pairSin a b*d)*(QuarterSupport.quarterSin a-QuarterSupport.quarterSin b)|≤
      (if b=a+2 then (2 : ℝ) else 0)+2*ε*|d| := by
  have hs := sine_linear_error_small d ε hε hsmall hd
  have hs1 : |Real.sin d + -d|≤2*ε*|d| := by simpa only [sub_eq_add_neg] using hs
  have hs2 : |-d+Real.sin d|≤2*ε*|d| := by rw [add_comm]; exact hs1
  have hs3 : |-Real.sin d+d|≤2*ε*|d| := by
    rw [show -Real.sin d+d= -(Real.sin d-d) by ring,abs_neg]
    exact hs
  have hs4 : |d+ -Real.sin d|≤2*ε*|d| := by rw [add_comm]; exact hs3
  have hc := Real.abs_cos_le_one d
  have he := mul_nonneg hε (abs_nonneg d)
  fin_cases a <;> fin_cases b <;>
    norm_num [QuarterSupport.pairCos,QuarterSupport.pairSin,
      QuarterSupport.quarterCos,QuarterSupport.quarterSin,Fin.add_def] <;>
    norm_num [← neg_sub,abs_neg,abs_mul,Fin.ext_iff] <;>
    nlinarith only [hs,hs1,hs2,hs3,hs4,hc,he]

noncomputable def softPhysicalRow {n : ℕ} (G : Graph n) (θ : Phase n)
    (j : Fin n → Fin 4) (s : Fin 4 → ℝ) (a : Fin n) : ℝ :=
  ∑ b,edge G a b*Real.cos (θ a-θ b)*(s (j a)-s (j b))

noncomputable def softLinearRow {n : ℕ} (W : Fin n → Fin n → ℝ)
    (j : Fin n → Fin 4) (u : Phase n) (s : Fin 4 → ℝ) (a : Fin n) : ℝ :=
  -(∑ b,W a b*QuarterSupport.pairSin (j a) (j b)*(u a-u b)*(s (j a)-s (j b)))

theorem soft_row_taylor_bound {n : ℕ} (G : Graph n) (θ : Phase n) (α : ℝ)
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0≤ε) (hu : ∀ a,|u a|≤ε) (s : Fin 4 → ℝ)
    (hs : ∀ a b d,|d|≤2*ε→
      |(QuarterSupport.pairCos a b*Real.cos d-QuarterSupport.pairSin a b*Real.sin d+
        QuarterSupport.pairSin a b*d)*(s a-s b)|≤
        (if b=a+2 then (2 : ℝ) else 0)+2*ε*|d|) (a : Fin n) :
    |softPhysicalRow G θ j s a-softLinearRow (edge G) j u s a|≤
      2*fullOppositeRow G j a+2*ε*((n : ℝ)*|u a|+∑ b,|u b|) := by
  classical
  have hp (b : Fin n) :
      |edge G a b*Real.cos (θ a-θ b)*(s (j a)-s (j b))+
        edge G a b*QuarterSupport.pairSin (j a) (j b)*(u a-u b)*(s (j a)-s (j b))|≤
      2*(if j b=j a+2 then edge G a b else 0)+2*ε*(|u a|+|u b|) := by
    have ht := hs (j a) (j b) (u a-u b) ((abs_sub (u a) (u b)).trans (by linarith only [hu a,hu b]))
    have hc := (pair_trig_of_lifts θ α j m u hθ a b).1
    rw [← hc] at ht
    have hm := mul_le_mul_of_nonneg_left ht (edge_nonneg G a b)
    have hd := mul_le_mul_of_nonneg_left (abs_sub (u a) (u b)) (show 0≤2*ε by positivity)
    have he := mul_le_mul_of_nonneg_right (edge_le_one G a b) (show 0≤2*ε*|u a-u b| by positivity)
    have hid :
        |edge G a b*Real.cos (θ a-θ b)*(s (j a)-s (j b))+
          edge G a b*QuarterSupport.pairSin (j a) (j b)*(u a-u b)*(s (j a)-s (j b))|=
        edge G a b*|(Real.cos (θ a-θ b)+QuarterSupport.pairSin (j a) (j b)*(u a-u b))*(s (j a)-s (j b))| := by
      calc
        _=|edge G a b*((Real.cos (θ a-θ b)+QuarterSupport.pairSin (j a) (j b)*(u a-u b))*(s (j a)-s (j b)))| := by congr 1; ring
        _=_ := by rw [abs_mul,abs_of_nonneg (edge_nonneg G a b)]
    rw [hid]
    split_ifs at * <;> nlinarith only [hm,hd,he]
  have he : softPhysicalRow G θ j s a-softLinearRow (edge G) j u s a=
      ∑ b,(edge G a b*Real.cos (θ a-θ b)*(s (j a)-s (j b))+
        edge G a b*QuarterSupport.pairSin (j a) (j b)*(u a-u b)*(s (j a)-s (j b))) := by
    simp [softPhysicalRow,softLinearRow,Finset.sum_add_distrib]
  rw [he]
  calc
    _≤∑ b,|edge G a b*Real.cos (θ a-θ b)*(s (j a)-s (j b))+
      edge G a b*QuarterSupport.pairSin (j a) (j b)*(u a-u b)*(s (j a)-s (j b))| :=
        Finset.abs_sum_le_sum_abs _ _
    _≤∑ b,(2*(if j b=j a+2 then edge G a b else 0)+2*ε*(|u a|+|u b|)) :=
      Finset.sum_le_sum (fun b _ => hp b)
    _=_ := by
      simp only [Finset.sum_add_distrib,mul_add,← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,fullOppositeRow]

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.soft_row_taylor_bound
