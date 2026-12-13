import ExplicitCandidate

namespace KuramotoCore.RationalInterval

theorem add_bounds {x y a b c d : ℝ} (hx : a≤x ∧ x≤b) (hy : c≤y ∧ y≤d) :
    a+c≤x+y ∧ x+y≤b+d := ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem neg_bounds {x a b : ℝ} (hx : a≤x ∧ x≤b) : -b≤-x ∧ -x≤-a :=
  ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem widen {x a b L U : ℝ} (hx : a≤x ∧ x≤b) (hl : L≤a) (hu : b≤U) :
    L≤x ∧ x≤U := ⟨hl.trans hx.1,hx.2.trans hu⟩

theorem mul_lower {x y a b c d L : ℝ} (hx : a≤x ∧ x≤b) (hy : c≤y ∧ y≤d)
    (hac : L≤a*c) (had : L≤a*d) (hbc : L≤b*c) (hbd : L≤b*d) : L≤x*y := by
  by_cases h : 0≤y
  · have hxy := mul_le_mul_of_nonneg_right hx.1 h
    by_cases ha : 0≤a
    · exact hac.trans ((mul_le_mul_of_nonneg_left hy.1 ha).trans hxy)
    · exact had.trans ((mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge ha)).trans hxy)
  · have hxy := mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge h)
    by_cases hb : 0≤b
    · exact hbc.trans ((mul_le_mul_of_nonneg_left hy.1 hb).trans hxy)
    · exact hbd.trans ((mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge hb)).trans hxy)

theorem mul_upper {x y a b c d U : ℝ} (hx : a≤x ∧ x≤b) (hy : c≤y ∧ y≤d)
    (hac : a*c≤U) (had : a*d≤U) (hbc : b*c≤U) (hbd : b*d≤U) : x*y≤U := by
  by_cases h : 0≤y
  · have hxy := mul_le_mul_of_nonneg_right hx.2 h
    by_cases hb : 0≤b
    · exact (hxy.trans (mul_le_mul_of_nonneg_left hy.2 hb)).trans hbd
    · exact (hxy.trans (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge hb))).trans hbc
  · have hxy := mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge h)
    by_cases ha : 0≤a
    · exact (hxy.trans (mul_le_mul_of_nonneg_left hy.2 ha)).trans had
    · exact (hxy.trans (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge ha))).trans hac

theorem mul_bounds {x y a b c d L U : ℝ} (hx : a≤x ∧ x≤b) (hy : c≤y ∧ y≤d)
    (hlac : L≤a*c) (hlad : L≤a*d) (hlbc : L≤b*c) (hlbd : L≤b*d)
    (huac : a*c≤U) (huad : a*d≤U) (hubc : b*c≤U) (hubd : b*d≤U) :
    L≤x*y ∧ x*y≤U :=
  ⟨mul_lower hx hy hlac hlad hlbc hlbd,mul_upper hx hy huac huad hubc hubd⟩

theorem inv_pos_bounds {x a b : ℝ} (hx : a≤x ∧ x≤b) (ha : 0<a) :
    1/b≤1/x ∧ 1/x≤1/a := by
  have hp : 0<x := ha.trans_le hx.1
  exact ⟨one_div_le_one_div_of_le hp hx.2,one_div_le_one_div_of_le ha hx.1⟩

theorem inv_neg_bounds {x a b : ℝ} (hx : a≤x ∧ x≤b) (hb : b<0) :
    1/b≤1/x ∧ 1/x≤1/a := by
  have h := inv_pos_bounds (neg_bounds hx) (neg_pos.mpr hb)
  simp only [div_neg,neg_le_neg_iff] at h
  exact ⟨h.2,h.1⟩

end KuramotoCore.RationalInterval

#print axioms KuramotoCore.RationalInterval.mul_bounds
#print axioms KuramotoCore.RationalInterval.inv_neg_bounds
