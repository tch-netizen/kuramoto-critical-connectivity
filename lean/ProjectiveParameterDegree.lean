import ProjectiveParameterCapacity

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.Projective

open ProjectiveMoments

def topologyRemainder {n : ℕ} (ca co : ℝ) (j : Fin n → Fin 4) (a : Phase n) : ℝ :=
  ca*(rawSecond (quarterSet j 0) a+rawSecond (quarterSet j 2) a)*
    (rawSecond (quarterSet j 1) a+rawSecond (quarterSet j 3) a)+
  co*(rawSecond (quarterSet j 0) a*rawSecond (quarterSet j 2) a+
    rawSecond (quarterSet j 1) a*rawSecond (quarterSet j 3) a)

theorem localMinimum_parameter_degree_envelope {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ) (φ : ℝ) (j : Fin n → Fin 4)
    (hselected : ∀ i,Real.cos (offset θ φ j i)=QuarterCenter.c θ φ i)
    {k ca co : ℝ} (hc : NumeratorEnvelope k ca co)
    (d : ℝ) (hdegree : ∀ i,d≤(G.degree i : ℝ)+1) :
    0≤nonoppositeParameterSum k j (QuarterCenter.c θ φ) (coordinate θ φ j)-
      10*d*QuarterCenter.V θ φ+2*topologyRemainder ca co j (coordinate θ φ j) := by
  let w := QuarterCenter.c θ φ
  let a := coordinate θ φ j
  have hcap := parameter_capacity_sum G j w a hc (QuarterCenter.c_nonneg θ φ)
    (selected_radical_weight θ φ j hselected) (selected_coordinate_abs_le_one θ φ j hselected)
  have he : (∑ i,∑ l,closedEdge G i l*parameterShiftedPair k (j i) (j l) (w i) (w l) (a i) (a l)) =
      (∑ i,∑ l,closedEdge G i l*w i*w l*numerator (j i) (j l) k (a i) (a l))+
      (∑ i,∑ l,closedEdge G i l*(5*w i*(a i)^2+5*w l*(a l)^2)) := by
    simp only [parameterShiftedPair,mul_add,Finset.sum_add_distrib]
    simp only [mul_assoc]
    ring
  rw [he,closed_shift_sum] at hcap
  have hnum := localMinimum_closed_numerator_sum_eq G h φ j hselected k
  change (∑ i,∑ l,closedEdge G i l*w i*w l*numerator (j i) (j l) k (a i) (a l))=2*form G θ j a at hnum
  rw [hnum] at hcap
  have hp := localMinimum_form_nonneg G h j a
  have hd := degree_weighted_lower G w a d (QuarterCenter.c_nonneg θ φ) hdegree
  have hv := selected_variance_identity θ φ j hselected
  change (∑ i,w i*(a i)^2)=QuarterCenter.V θ φ at hv
  rw [hv] at hd
  change 0≤nonoppositeParameterSum k j w a-10*d*QuarterCenter.V θ φ+2*topologyRemainder ca co j a
  unfold topologyRemainder
  nlinarith only [hcap,hp,hd]

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.localMinimum_parameter_degree_envelope
