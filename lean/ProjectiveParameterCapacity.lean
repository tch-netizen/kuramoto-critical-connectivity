import ProjectiveParameterPairs
import ProjectiveShiftAggregation

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.Projective

open ProjectiveMoments

def pairRemainder (ca co : ℝ) (j l : Fin 4) (a b : ℝ) : ℝ :=
  if l=j then 0 else if l=j+2 then co*a^2*b^2 else ca*a^2*b^2

theorem parameter_adjacent_lower {k ca co : ℝ} (hc : NumeratorEnvelope k ca co)
    (j l : Fin 4) (w z a b : ℝ) (hw0 : 0≤w) (hz0 : 0≤z)
    (hw : w*radical a=1) (hz : z*radical b=1) (ha : |a|≤1) (hb : |b|≤1)
    (hne : l≠j) (hno : l≠j+2) : -ca*a^2*b^2≤parameterShiftedPair k j l w z a b := by
  have hcases : l=j ∨ l=j+1 ∨ l=j+2 ∨ l=j+3 := by fin_cases j <;> fin_cases l <;> decide
  rcases hcases with he | he | he | he
  · exact (hne he).elim
  · rw [he]
    exact (parameter_weighted_bounds hc j w z a b hw0 hz0 hw hz ha hb).2.1
  · exact (hno he).elim
  · rw [he]
    have hstep : (j+3)+1=j := by fin_cases j <;> decide
    have hh := (parameter_weighted_bounds hc (j+3) z w b a hz0 hw0 hz hw hb ha).2.1
    rw [hstep,parameterShiftedPair_symm] at hh
    nlinarith only [hh]

theorem parameter_pair_capacity {k ca co : ℝ} (hc : NumeratorEnvelope k ca co)
    (j l : Fin 4) (P w z a b : ℝ) (hP0 : 0≤P) (hP1 : P≤1)
    (hw0 : 0≤w) (hz0 : 0≤z) (hw : w*radical a=1) (hz : z*radical b=1)
    (ha : |a|≤1) (hb : |b|≤1) :
    P*parameterShiftedPair k j l w z a b≤
      (if l=j+2 then 0 else parameterShiftedPair k j l w z a b)+pairRemainder ca co j l a b := by
  have hsameNe : j≠j+2 := by fin_cases j <;> decide
  by_cases hsame : l=j
  · subst l
    simp only [if_neg hsameNe,pairRemainder,if_true,add_zero]
    have hh := (parameter_weighted_bounds hc j w z a b hw0 hz0 hw hz ha hb).1
    exact capacity_scalar_upper P _ _ hP0 hP1 hh le_rfl
  · by_cases hop : l=j+2
    · rw [if_pos hop,pairRemainder,if_neg hsame,if_pos hop,zero_add]
      rw [hop]
      exact capacity_scalar_upper P _ _ hP0 hP1
        (mul_nonneg (mul_nonneg hc.2.1 (sq_nonneg a)) (sq_nonneg b))
        (parameter_weighted_bounds hc j w z a b hw0 hz0 hw hz ha hb).2.2
    · rw [if_neg hop,pairRemainder,if_neg hsame,if_neg hop]
      have hh := parameter_adjacent_lower hc j l w z a b hw0 hz0 hw hz ha hb hsame hop
      exact capacity_scalar_lower P _ _ hP0 hP1
        (mul_nonneg (mul_nonneg hc.1 (sq_nonneg a)) (sq_nonneg b)) (by nlinarith only [hh])

theorem raw_pair_product {n : ℕ} (S T : Finset (Fin n)) (a : Phase n) :
    (∑ i ∈ S,∑ l ∈ T,(a i)^2*(a l)^2)=rawSecond S a*rawSecond T a := by
  unfold rawSecond
  simp only [← Finset.mul_sum,← Finset.sum_mul]

theorem pairRemainder_group_sum {n : ℕ} (j : Fin n → Fin 4) (a : Phase n) (ca co : ℝ) :
    (∑ i,∑ l,pairRemainder ca co (j i) (j l) (a i) (a l)) =
      2*ca*(rawSecond (quarterSet j 0) a+rawSecond (quarterSet j 2) a)*
        (rawSecond (quarterSet j 1) a+rawSecond (quarterSet j 3) a)+
      2*co*(rawSecond (quarterSet j 0) a*rawSecond (quarterSet j 2) a+
        rawSecond (quarterSet j 1) a*rawSecond (quarterSet j 3) a) := by
  classical
  let Z := fun r=>rawSecond (quarterSet j r) a
  have he : (∑ i,∑ l,pairRemainder ca co (j i) (j l) (a i) (a l)) =
      ∑ r,∑ s,if s=r then 0 else if s=r+2 then co*Z r*Z s else ca*Z r*Z s := by
    rw [grouped_pair_sum j (fun r s i l=>pairRemainder ca co r s (a i) (a l))]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro s hs
    unfold pairRemainder
    split_ifs
    all_goals try simp only [Finset.sum_const_zero]
    all_goals
      simp_rw [mul_assoc,← Finset.mul_sum]
      rw [← Finset.sum_mul]
      dsimp [Z,rawSecond]
  rw [he]
  have hadd (r : Fin 4) : r+2=![2,3,0,1] r := by fin_cases r <;> decide
  simp only [fin4_sum]
  simp [hadd]
  dsimp [Z]
  ring

def nonoppositeParameterSum {n : ℕ} (k : ℝ) (j : Fin n → Fin 4) (w a : Phase n) : ℝ :=
  ∑ i,∑ l,if j l=j i+2 then 0 else parameterShiftedPair k (j i) (j l) (w i) (w l) (a i) (a l)

theorem parameter_capacity_sum {n : ℕ} (G : Graph n) (j : Fin n → Fin 4) (w a : Phase n)
    {k ca co : ℝ} (hc : NumeratorEnvelope k ca co)
    (hw : ∀ i,0≤w i) (hr : ∀ i,w i*radical (a i)=1) (ha : ∀ i,|a i|≤1) :
    (∑ i,∑ l,closedEdge G i l*parameterShiftedPair k (j i) (j l) (w i) (w l) (a i) (a l))≤
      nonoppositeParameterSum k j w a+
      2*ca*(rawSecond (quarterSet j 0) a+rawSecond (quarterSet j 2) a)*
        (rawSecond (quarterSet j 1) a+rawSecond (quarterSet j 3) a)+
      2*co*(rawSecond (quarterSet j 0) a*rawSecond (quarterSet j 2) a+
        rawSecond (quarterSet j 1) a*rawSecond (quarterSet j 3) a) := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun l _ =>
      parameter_pair_capacity hc (j i) (j l) (closedEdge G i l) (w i) (w l) (a i) (a l)
        (closedEdge_nonneg G i l) (closedEdge_le_one G i l) (hw i) (hw l) (hr i) (hr l) (ha i) (ha l)))
  simpa only [Finset.sum_add_distrib,nonoppositeParameterSum,pairRemainder_group_sum,add_assoc] using hh

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.parameter_pair_capacity
#print axioms KuramotoCore.Round12.Projective.pairRemainder_group_sum
#print axioms KuramotoCore.Round12.Projective.parameter_capacity_sum
