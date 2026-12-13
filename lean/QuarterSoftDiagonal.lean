import QuarterPhysicalQuotient

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

open Round12.TinyTrial

theorem small_sine_product_bounds (d : ℝ) (hd : |d|≤1) :
    0≤d*Real.sin d ∧ d*Real.sin d≤d^2 := by
  have hs := mul_le_mul_of_nonneg_left (Round12.abs_sin_sub_identity_le_cube d) (abs_nonneg d)
  have he : |d| * (|d|^3/6)=d^4/6 := by
    calc
      _ = (|d|^2)^2/6 := by ring
      _ = _ := by rw [sq_abs]; ring
  rw [← abs_mul,he] at hs
  have hlo := (abs_le.mp hs).1
  have hsq : d^2≤1 := by
    have hh := (sq_le_sq₀ (abs_nonneg d) (by norm_num : (0 : ℝ)≤1)).mpr hd
    simpa only [sq_abs,one_pow] using hh
  have hfour := mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hsq)
  have hu := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x:=d)) (abs_nonneg d)
  rw [← abs_mul,← pow_two,sq_abs] at hu
  constructor
  · nlinarith only [hlo,hfour,sq_nonneg d]
  · exact (le_abs_self _).trans hu

theorem small_adjacent_remainder (d ε : ℝ) (hε : 0≤ε) (hd : |d|≤2*ε) :
    |Real.sin d-d*Real.cos d|≤2*ε*d^2 := by
  have hs := Round12.abs_sin_sub_mul_cos_le_cube d
  have he : |d|^3=|d| * d^2 := by
    calc
      _ = |d| * |d|^2 := by ring
      _ = _ := by rw [sq_abs]
  rw [he] at hs
  have hm := mul_le_mul_of_nonneg_right hd (sq_nonneg d)
  have hnon := mul_nonneg hε (sq_nonneg d)
  nlinarith only [hs,hm,hnon]

theorem corrected_quarter_adjacent_cost (a b : Fin 4) (d ε : ℝ)
    (hε : 0≤ε) (hsmall : ε≤1/2) (hd : |d|≤2*ε) :
    (if adjacent a b then QuarterSupport.pairCos a b*Real.cos d-
      QuarterSupport.pairSin a b*Real.sin d else 0)+
      (QuarterSupport.pairSin a b*Real.cos d+QuarterSupport.pairCos a b*Real.sin d)*d≤
      (if a=b then d^2 else 0)+2*ε*d^2 := by
  have hs := small_sine_product_bounds d (by linarith only [hd,hsmall])
  have hr := abs_le.mp (small_adjacent_remainder d ε hε hd)
  have hn := mul_nonneg hε (sq_nonneg d)
  fin_cases a <;> fin_cases b <;>
    norm_num [adjacent,QuarterSupport.pairCos,QuarterSupport.pairSin,
      QuarterSupport.quarterCos,QuarterSupport.quarterSin] <;>
    nlinarith only [hs.1,hs.2,hr.1,hr.2,hn]

noncomputable def adjacentCurvatureSum {n : ℕ} (G : Graph n) (θ : Phase n)
    (j : Fin n → Fin 4) : ℝ :=
  (1/2 : ℝ)*∑ a,∑ b,if adjacent (j a) (j b) then edge G a b*Real.cos (θ a-θ b) else 0

noncomputable def samePhaseDirichlet {n : ℕ} (G : Graph n)
    (j : Fin n → Fin 4) (u : Phase n) : ℝ :=
  (1/2 : ℝ)*∑ a,∑ b,if j a=j b then edge G a b*(u a-u b)^2 else 0

theorem physical_stationarity_profile_identity {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (u : Phase n) :
    (∑ a,∑ b,edge G a b*Real.sin (θ a-θ b)*(u a-u b))=0 := by
  classical
  have hforce (a : Fin n) : (∑ b,edge G a b*Real.sin (θ a-θ b))=0 := by
    have hh := (localMinimum_vertex_conditions G h a).1
    simpa only [edge,ite_mul,one_mul,zero_mul] using hh
  have hh := skew_difference_sum (fun a b => edge G a b*Real.sin (θ a-θ b)) (by
    intro a b
    dsimp only
    rw [edge_symm G b a,show θ b-θ a= -(θ a-θ b) by ring,Real.sin_neg]
    ring) u
  simp only [hforce,mul_zero,Finset.sum_const_zero] at hh
  linarith only [hh]

/-- An exact finite upper bound for the common adjacent soft diagonal,
obtained from actual stationarity and a controlled sine remainder. -/
theorem physical_soft_diagonal_upper {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0≤ε) (hsmall : ε≤1/2) (hu : ∀ a,|u a|≤ε) :
    adjacentCurvatureSum G θ j≤samePhaseDirichlet G j u+2*ε*(n : ℝ)*variance Finset.univ u := by
  have hp (a b : Fin n) :
      (if adjacent (j a) (j b) then edge G a b*Real.cos (θ a-θ b) else 0)+
        edge G a b*Real.sin (θ a-θ b)*(u a-u b)≤
      (if j a=j b then edge G a b*(u a-u b)^2 else 0)+2*ε*(u a-u b)^2 := by
    obtain ⟨hc,hs⟩ := pair_trig_of_lifts θ α j m u hθ a b
    have ht := corrected_quarter_adjacent_cost (j a) (j b) (u a-u b) ε hε hsmall
      ((abs_sub (u a) (u b)).trans (by linarith only [hu a,hu b]))
    have hm := mul_le_mul_of_nonneg_left ht (edge_nonneg G a b)
    have he := mul_le_mul_of_nonneg_left (edge_le_one G a b)
      (show 0≤2*ε*(u a-u b)^2 by positivity)
    rw [hc,hs]
    split_ifs at * <;> nlinarith only [hm,he]
  have hsum := Finset.sum_le_sum (fun a (_ : a∈(Finset.univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun b (_ : b∈(Finset.univ : Finset (Fin n))) => hp a b))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,physical_stationarity_profile_identity G h u,
    add_zero] at hsum
  have hpair := sameSquares_univ_upper (fun _ : Fin n => (0 : Fin 4)) u
  simp only [sameSquares,ite_true] at hpair
  have hmul := mul_le_mul_of_nonneg_left hpair (show 0≤ε by exact hε)
  unfold adjacentCurvatureSum samePhaseDirichlet
  nlinarith only [hsum,hmul]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.physical_soft_diagonal_upper
