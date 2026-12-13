import QuarticKeys

namespace KuramotoCore.Round12.Quartic

noncomputable def eval (v : Raw → ℝ) (l : Form) : ℝ :=
  (l.map (fun p => (p.1:ℝ)*v p.2)).sum

@[simp] theorem eval_nil (v : Raw → ℝ) : eval v [] = 0 := rfl

@[simp] theorem eval_cons (v : Raw → ℝ) (p : ℤ × Raw) (l : Form) :
    eval v (p::l) = (p.1:ℝ)*v p.2 + eval v l := rfl

@[simp] theorem eval_append (v : Raw → ℝ) (l m : Form) :
    eval v (l++m) = eval v l + eval v m := by simp [eval]

theorem eval_flatMap {α : Type} (v : Raw → ℝ) (l : List α) (f : α → Form) :
    eval v (l.flatMap f) = (l.map (fun i => eval v (f i))).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,eval_append,ih,List.map_cons,List.sum_cons]

end KuramotoCore.Round12.Quartic

#print axioms KuramotoCore.Round12.Quartic.eval_flatMap
