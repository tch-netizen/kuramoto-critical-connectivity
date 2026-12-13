import GaugeFastRender

namespace KuramotoCore.Round12.Quartic.Gauge.Fast.Wide

theorem valid_join {l m : List Cell} {r t : List Output}
    (h : allValid l r = true) (h' : allValid m t = true) :
    allValid (l++m) (r++t) = true := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact h'
    | cons => simp [allValid] at h
  | cons p l ih =>
    rcases p with ⟨a,b,d⟩
    cases r with
    | nil => simp [allValid] at h
    | cons o r =>
      simp only [allValid,List.cons_append,Bool.and_eq_true] at h ⊢
      exact ⟨h.1,ih h.2⟩

theorem valid_split {l : List Cell} {r : List Output} (n : ℕ)
    (h : allValid (l.take n) (r.take n) = true)
    (h' : allValid (l.drop n) (r.drop n) = true) :
    allValid l r = true := by simpa only [List.take_append_drop] using valid_join h h'

theorem render_join {l m : List Cell} {r t : List Output} (h : allValid l r = true)
    (e : Bool) (s : ℕ) :
    render e s (l++m) (r++t) = render e s l r ++ render e s m t := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons => simp [allValid] at h
  | cons p l ih =>
    rcases p with ⟨a,b,d⟩
    cases r with
    | nil => simp [allValid] at h
    | cons o r =>
      rw [allValid,Bool.and_eq_true] at h
      simp only [List.cons_append,render,ih h.2,List.append_assoc]

theorem dom_split {l : List Cell} {r : List Output} {e : Bool} {s : ℕ}
    {u v : KeyForm} (n : ℕ) (h : allValid (l.take n) (r.take n) = true)
    (hu : Dom (render e s (l.take n) (r.take n)) u)
    (hv : Dom (render e s (l.drop n) (r.drop n)) v) :
    Dom (render e s l r) (u++v) := by
  have hr := render_join (m:=l.drop n) (t:=r.drop n) h e s
  rw [List.take_append_drop,List.take_append_drop] at hr
  rw [hr]
  exact hu.append hv

end KuramotoCore.Round12.Quartic.Gauge.Fast.Wide

#print axioms KuramotoCore.Round12.Quartic.Gauge.Fast.Wide.dom_split
