import Hull700Vectors

namespace KuramotoCore.Round12.Hull

def plane700 (p q : Price) (i : Fin 8) (r : ℤ) : Bool :=
  (List.finRange 8).all fun j =>
    if i≤j then (List.finRange 4).all (testVertex700 p q i j r) else true

private theorem plane700_sound {p q : Price} {i j : Fin 8} (h : i≤j) {r : ℤ}
    (hp : plane700 p q i r) (x : ℝ) :
    0<vertex700 p.data q.data i j (r/10000) x + vertex700 p.data q.data j i (r/10000) x := by
  apply testVertex700_sound
  simp only [plane700,List.all_eq_true] at hp
  have hh := hp j (by simp)
  rw [if_pos h,List.all_eq_true] at hh
  intro k
  exact hh k (by simp)

theorem allPlanes700 {p q : Price}
    (h : ∀ i,plane700 p q i 9000 ∧ plane700 p q i 10000) : Rows700 p.data q.data := by
  have hh (i j : Fin 8) (hij : i≤j) (R : ℝ) (hr : R=9/10 ∨ R=1) (x : ℝ) :
      0<vertex700 p.data q.data i j R x + vertex700 p.data q.data j i R x := by
    rcases hr with rfl|rfl
    · rw [show (9/10:ℝ)=((9000:ℤ):ℝ)/10000 by norm_num]
      exact plane700_sound hij (h i).1 x
    · rw [show (1:ℝ)=((10000:ℤ):ℝ)/10000 by norm_num]
      exact plane700_sound hij (h i).2 x
  intro i j R hr x
  rcases le_total i j with hij|hji
  · exact hh i j hij R hr x
  · rw [add_comm]
    exact hh j i hji R hr x

#print axioms plane700
#print axioms allPlanes700

end KuramotoCore.Round12.Hull
