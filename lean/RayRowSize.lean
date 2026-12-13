import RayRowCost

namespace KuramotoCore.Round12.Rays.RowCheck

abbrev Fits (x : ℤ) (n : ℕ) := |x|≤(2:ℤ)^n

variable {x y : ℤ} {m n : ℕ}

theorem Fits.raise (hx : Fits x m) (h : m≤n) : Fits x n :=
  hx.trans (pow_le_pow_right₀ (by decide) h)

theorem Fits.times (hx : Fits x m) (hy : Fits y n) : Fits (x*y) (m+n) := by
  unfold Fits
  rw [abs_mul,pow_add]
  exact mul_le_mul hx hy (abs_nonneg _) (by positivity)

theorem Fits.plus (hx : Fits x m) (hy : Fits y n) : Fits (x+y) (max m n+1) := by
  apply (abs_add_le x y).trans
  rw [pow_succ,mul_two]
  exact add_le_add (hx.raise (le_max_left _ _)) (hy.raise (le_max_right _ _))

theorem Fits.minus (hx : Fits x m) (hy : Fits y n) : Fits (x-y) (max m n+1) := by
  rw [sub_eq_add_neg]
  exact hx.plus (show Fits (-y) n from by simpa only [Fits,abs_neg] using hy)

theorem Fits.dot {v w : FourInt} (hv : ∀i,Fits (v i) m) (hw : ∀i,Fits (w i) n) :
    Fits (dot4 v w) (m+n+2) := by
  rw [dot4,add_assoc]
  have h (i) := (hv i).times (hw i)
  simpa only [max_self] using ((h 0).plus (h 1)).plus ((h 2).plus (h 3))

abbrev Bounds (p : Fin 8 → Raw) (t : Fin 8) (lo hi : ℕ) :=
  ∀i,Fits ((p i).c:ℤ) 32 ∧ Fits (level lo hi i) 32 ∧
    (∀q,Fits (corner t lo hi i q) 32) ∧
    (∀q,Fits ((p i).a q) 48) ∧ (∀q k,Fits ((p i).P q k) 48) ∧
    (∀l a q,Fits ((p i).W l a q) 48)

theorem term_bound {p : Fin 8 → Raw} {t : Fin 8} {lo hi : ℕ}
    (h : Bounds p t lo hi) (l : Fin 8) (a : Fin 4) (i j k : Fin 8) :
    Fits (term p t lo hi l a i j k-1) 200 := by
  obtain ⟨hc,_,_,ha,hp,hw⟩ := h i
  obtain ⟨_,hj,hv,_⟩ := h j
  obtain ⟨_,hk,hu,_⟩ := h k
  have h42 : Fits 2771600000000 42 := by decide
  have h29 : Fits 400000000 29 := by decide
  have h14 : Fits 10000 14 := by decide
  have h13 : Fits 5000 13 := by decide
  have h0 : Fits 1 0 := by decide
  have hlin := ((h42.times (hw l a 0)).minus
      (h14.times (Fits.dot (fun q=>hw l a (idx q)) hv))).minus
      ((h13.times hj).times (hw l a 6))
  have hstat := hc.times ((h42.times (Fits.dot ha hv)).minus
      (h13.times (Fits.dot hv (fun q=>Fits.dot (hp q) hu))))
  exact ((((h29.times hk).times hlin).plus hstat).minus h0).raise (by decide)

end KuramotoCore.Round12.Rays.RowCheck

#print axioms KuramotoCore.Round12.Rays.RowCheck.term_bound
