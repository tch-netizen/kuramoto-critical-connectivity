import ProjectiveCapacityEnvelope

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.Projective

def nonoppositeShiftedSum {n : ℕ} (j : Fin n → Fin 4) (w a : Phase n) : ℝ :=
  ∑ i, ∑ l, if j l=j i+2 then 0 else shiftedPair (j i) (j l) (w i) (w l) (a i) (a l)

theorem quartic_pair_sum {n : ℕ} (a : Phase n) :
    (∑ i, ∑ l, 4*(a i)^2*(a l)^2) = 4*(∑ i, (a i)^2)^2 := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,← Finset.mul_sum]
  ring

theorem closed_shift_sum {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (w a : Phase n) :
    (∑ i, ∑ l, closedEdge G i l*(5*w i*(a i)^2+5*w l*(a l)^2)) =
      10*∑ i, w i*(a i)^2*((G.degree i : ℝ)+1) := by
  simp only [mul_add,Finset.sum_add_distrib]
  have hswap : (∑ i, ∑ l, closedEdge G i l*(5*w l*(a l)^2)) =
      (∑ i, ∑ l, closedEdge G i l*(5*w i*(a i)^2)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro l hl
    rw [closedEdge_symm G l i]
  rw [hswap]
  have hrow (i : Fin n) : (∑ l, closedEdge G i l*(5*w i*(a i)^2)) =
      5*(w i*(a i)^2*((G.degree i : ℝ)+1)) := by
    rw [← Finset.sum_mul,sum_closedEdge_eq_degree]
    ring
  simp_rw [hrow]
  simp only [← Finset.mul_sum]
  ring_nf
  rw [Finset.sum_add_distrib]
  ring

theorem degree_weighted_lower {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (w a : Phase n) (d : ℝ) (hw : ∀ i,0≤w i)
    (hdegree : ∀ i,d≤(G.degree i : ℝ)+1) :
    d*(∑ i,w i*(a i)^2) ≤ ∑ i,w i*(a i)^2*((G.degree i : ℝ)+1) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  nlinarith only [mul_le_mul_of_nonneg_left (hdegree i)
    (mul_nonneg (hw i) (sq_nonneg (a i)))]

theorem capacity_sum_envelope {n : ℕ} (G : Graph n)
    (j : Fin n → Fin 4) (w a : Phase n)
    (hw : ∀ i,0≤w i) (hr : ∀ i,w i*radical (a i)=1)
    (ha : ∀ i,|a i|≤1) :
    (∑ i, ∑ l, closedEdge G i l*shiftedPair (j i) (j l) (w i) (w l) (a i) (a l)) ≤
      nonoppositeShiftedSum j w a+4*(∑ i,(a i)^2)^2 := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun l _ =>
      pair_capacity_envelope (j i) (j l) (closedEdge G i l) (w i) (w l) (a i) (a l)
        (closedEdge_nonneg G i l) (closedEdge_le_one G i l)
        (hw i) (hw l) (hr i) (hr l) (ha i) (ha l)))
  simpa only [Finset.sum_add_distrib,nonoppositeShiftedSum,quartic_pair_sum] using hh

theorem selected_radical_weight {n : ℕ} (θ : Phase n) (φ : ℝ) (j : Fin n → Fin 4)
    (hselected : ∀ i,Real.cos (offset θ φ j i)=QuarterCenter.c θ φ i) (i : Fin n) :
    QuarterCenter.c θ φ i*radical (coordinate θ φ j i)=1 := by
  unfold radical
  rw [selected_radical_identity θ φ j hselected i]
  field_simp [ne_of_gt (QuarterCenter.c_pos θ φ i)]

/-- The projective capacity envelope is a necessary inequality for actual local
minima, retaining the graph's closed degrees and all original vertex pairs. -/
theorem localMinimum_degree_envelope {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ) (φ : ℝ) (j : Fin n → Fin 4)
    (hselected : ∀ i,Real.cos (offset θ φ j i)=QuarterCenter.c θ φ i)
    (d : ℝ) (hdegree : ∀ i,d≤(G.degree i : ℝ)+1) :
    0 ≤ nonoppositeShiftedSum j (QuarterCenter.c θ φ) (coordinate θ φ j) -
      10*d*QuarterCenter.V θ φ + 4*(∑ i,(coordinate θ φ j i)^2)^2 := by
  let w := QuarterCenter.c θ φ
  let a := coordinate θ φ j
  have hc := capacity_sum_envelope G j w a (QuarterCenter.c_nonneg θ φ)
    (selected_radical_weight θ φ j hselected) (selected_coordinate_abs_le_one θ φ j hselected)
  have he : (∑ i, ∑ l, closedEdge G i l*shiftedPair (j i) (j l) (w i) (w l) (a i) (a l)) =
      (∑ i, ∑ l, closedEdge G i l*w i*w l*numerator (j i) (j l) 0 (a i) (a l)) +
      (∑ i, ∑ l, closedEdge G i l*(5*w i*(a i)^2+5*w l*(a l)^2)) := by
    simp only [shiftedPair,mul_add,Finset.sum_add_distrib]
    simp only [mul_assoc]
    ring
  rw [he,closed_shift_sum] at hc
  have hnum := localMinimum_closed_numerator_sum_eq G h φ j hselected 0
  change (∑ i,∑ l,closedEdge G i l*w i*w l*numerator (j i) (j l) 0 (a i) (a l)) =
    2*form G θ j a at hnum
  rw [hnum] at hc
  have hpos := localMinimum_form_nonneg G h j a
  have hd := degree_weighted_lower G w a d (QuarterCenter.c_nonneg θ φ) hdegree
  have hv := selected_variance_identity θ φ j hselected
  change (∑ i,w i*(a i)^2)=QuarterCenter.V θ φ at hv
  rw [hv] at hd
  change 0≤nonoppositeShiftedSum j w a-10*d*QuarterCenter.V θ φ+4*(∑ i,(a i)^2)^2
  nlinarith only [hc,hpos,hd]

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.localMinimum_degree_envelope
