import QuarticAggregationTable

namespace KuramotoCore.Round12.Quartic

noncomputable def Table.value (v : Key → ℝ) : Table → ℝ
  | .empty => 0
  | .node _ k z l r => (z:ℝ)*v k + value v l + value v r

theorem Table.value_insert (v : Key → ℝ) (tag : ℤ) (key : Key) (c : ℤ) (m : Table) :
    value v (insert tag key c m) = (c:ℝ)*v key + value v m := by
  induction m with
  | empty => simp [insert,value]
  | node p k z l r ihl ihr =>
    rw [insert]
    split
    · rw [value,value,ihl]
      ring
    split
    · rw [value,value,ihr]
      ring
    split
    · rename_i he
      have h : key = k := beq_iff_eq.mp he
      rw [h,value,value,Int.cast_add]
      ring
    · rw [value,value,ihr]
      ring

theorem Table.value_ofForm (v : Key → ℝ) (l : Form) :
    value v (ofForm l) = eval (v ∘ norm) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [ofForm,add,value_insert,ih,eval_cons]
    rfl

theorem score_bound {v : Key → ℝ} (hv : ∀ k, |v k| ≤ 1)
    (h0 : v (false,0,0,0,0) = 1) (k : Key) (z : ℤ) :
    (z:ℝ)*v k ≤ score k z := by
  rw [score]
  split
  · rename_i he
    rw [beq_iff_eq.mp he,h0,mul_one]
  · calc
      _ ≤ |(z:ℝ)*v k| := le_abs_self _
      _ = |(z:ℝ)| * |v k| := abs_mul _ _
      _ ≤ |(z:ℝ)| * 1 := mul_le_mul_of_nonneg_left (hv k) (abs_nonneg _)
      _ = ((|z|:ℤ):ℝ) := by rw [mul_one,Int.cast_abs]

theorem Table.value_le_upper {v : Key → ℝ} (hv : ∀ k, |v k| ≤ 1)
    (h0 : v (false,0,0,0,0) = 1) (m : Table) :
    value v m ≤ (upper m:ℝ) := by
  induction m with
  | empty => simp [value,upper]
  | node p k z l r ihl ihr =>
    rw [value,upper,Int.cast_add,Int.cast_add]
    exact add_le_add (add_le_add (score_bound hv h0 k z) ihl) ihr

theorem eval_le_upper {v : Key → ℝ} (hv : ∀ k, |v k| ≤ 1)
    (h0 : v (false,0,0,0,0) = 1) (l : Form) :
    eval (v ∘ norm) l ≤ ((Table.ofForm l).upper:ℝ) := by
  rw [← Table.value_ofForm]
  exact Table.value_le_upper hv h0 _

theorem check_lt_zero {L : Form} (h : check L = true) {val : Key → ℝ}
    (hv : ∀ k, |val k| ≤ 1) (h0 : val (false,0,0,0,0) = 1) :
    eval (val ∘ norm) L < 0 := by
  have hh : (Table.ofForm L).upper < 0 := of_decide_eq_true h
  exact (eval_le_upper hv h0 L).trans_lt (by exact_mod_cast hh)

end KuramotoCore.Round12.Quartic

#print axioms KuramotoCore.Round12.Quartic.check_lt_zero
