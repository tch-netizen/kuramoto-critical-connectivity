import HullPoly
import HullBoxes

noncomputable section
namespace KuramotoCore.Round12.Hull
open Real Arc.Digits

theorem ef_implements (p : Price) (gap : Bool) (i j : Fin 4) :
    Implements (ef p gap i j) (target p gap i j) :=
  fun u v w z X Y x y _ _ hu hw=>target_eval p gap i j u v w z X Y x y hu hw

def Safe (p : Price) (gap : Bool) (i j : Fin 4) :=
  ∀ x y : ℝ, 0≤x → x≤1 → 0≤y → y≤1 → 0≤target p gap i j x y

theorem safe_of_box {p : Price} {gap : Bool} {i j : Fin 4} {m : ℕ}
    (h : Box (target p gap i j) 0 m 0 m m) : Safe p gap i j := by
  intro x y hx hx' hy hy'
  have hm := Nat.cast_nonneg (α:=ℝ) m
  exact h x y (by rw [Nat.cast_zero]; positivity) (mul_le_of_le_one_right hm hx')
    (by rw [Nat.cast_zero]; positivity) (mul_le_of_le_one_right hm hy')

theorem p_symm (D : Data) (h : D.M.PosSemidef) (x y : ℝ) : D.P x y=D.P y x := by
  have hm : dotProduct (b5 x) (D.M.mulVec (b5 y))=dotProduct (b5 y) (D.M.mulVec (b5 x)) := by
    rw [Matrix.dotProduct_mulVec,dotProduct_comm]
    have hh : D.M.conjTranspose=D.M := h.isHermitian
    have he : Matrix.vecMul (b5 x) D.M=D.M.mulVec (b5 x) := by
      calc
        _ = Matrix.vecMul (b5 x) (D.M.conjTranspose) := by rw [hh]
        _ = _ := by simp only [Matrix.vecMul_conjTranspose,star_trivial]
    rw [he]
  unfold Data.P
  rw [hm,show 2*(y-x)=-(2*(x-y)) by ring,cos_neg]
  ring

theorem k_symm (D : Data) (x y : ℝ) : D.K x y=D.K y x := by
  unfold Data.K
  rw [show y-x=-(x-y) by ring,sin_neg,cos_neg,← neg_sub (c5 x) (c5 y),
    Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg]
  ring

theorem charge_symm (p : Price) (h : p.data.M.PosSemidef) (g : Bool) (x y : ℝ) :
    charge p g x y=charge p g y x := by
  unfold charge
  rw [p_symm _ h x y,k_symm _ x y]

theorem charge_nonneg (p : Price) (h : p.data.M.PosSemidef) (g : Bool)
    (hs : ∀i j : Fin 4,i≤j → Safe p g i j) (x y : ℝ) : 0≤charge p g x y := by
  obtain ⟨i,r,hr,hr',hx⟩ := chart x
  obtain ⟨j,s,hs₁,hs₂,hy⟩ := chart y
  rcases le_total i j with h₀|h₀
  · obtain ⟨L,hL,ht⟩ := hx E.x 1 r s (by simp) (by simp)
    obtain ⟨N,hN,hq⟩ := hy E.y 1 r s (by simp) (by simp)
    have he := hs i j h₀ r s hr hr' hs₁ hs₂
    rw [target,rep_ef _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hq] at he
    exact nonneg_of_mul_nonneg_right he (by positivity)
  · obtain ⟨L,hL,ht⟩ := hy E.x 1 s r (by simp) (by simp)
    obtain ⟨N,hN,hq⟩ := hx E.y 1 s r (by simp) (by simp)
    have he := hs j i h₀ s r hs₁ hs₂ hr hr'
    rw [target,rep_ef _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hq,charge_symm _ h g y x] at he
    exact nonneg_of_mul_nonneg_right he (by positivity)

theorem price_valid (p : Price) (hs : 0≤p.s) (hf : p.data.f.PosSemidef)
    (hm : p.data.M.PosSemidef) (ha : ∀x,0≤p.data.A x)
    (h₁ : ∀i j : Fin 4,i≤j → Safe p false i j)
    (h₂ : ∀i j : Fin 4,i≤j → Safe p true i j) : p.data.Valid := by
  refine ⟨Int.cast_nonneg.mpr hs,hf,hm,ha,charge_nonneg p hm false h₁,?_⟩
  intro x y
  have hh : 0≤4*(p.data.P x y-p.data.K x y) := charge_nonneg p hm true h₂ x y
  linarith only [hh]

end KuramotoCore.Round12.Hull
end

#print axioms KuramotoCore.Round12.Hull.price_valid
