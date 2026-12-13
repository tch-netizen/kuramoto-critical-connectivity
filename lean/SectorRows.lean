import SectorCoverage

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current

/-- Only these six coefficients of a profile enter the angular part of the score. -/
structure Row where
  A : ℝ
  J : Four
  L : ℝ

variable {m t d b r s : ℕ}

def Row.value (R : Row) (p : Profile d b) (μ : ℝ) (N : Four) (D : ℝ) (M : Four) (F : ℝ) :=
  F*(μ*R.A-dotProduct R.J N-D*(1/8)*R.L)+
    p.c*(μ*dotProduct p.a N-dotProduct N (p.P.mulVec M)*(1/2))

def InRows (p : Profile d b) (x : Arg) (R : Fin m → Row) (w : Fin m → ℝ) :=
  p.A x=ws w (fun i=>(R i).A) ∧ p.J x=blend w (fun i=>(R i).J) ∧
    p.L x=ws w (fun i=>(R i).L)

theorem row_value {p : Profile d b} {x : Arg} {R : Fin m → Row} {w : Fin m → ℝ}
    (hs : ∑i,w i=1) (h : InRows p x R w) (μ : ℝ) (N : Four) (D : ℝ) (M : Four) (F : ℝ) :
    p.cross μ x N D M F=ws w (fun i=>(R i).value p μ N D M F) := by
  unfold Profile.cross Row.value
  rw [ws_add,ws_const hs,ws_mul,ws_sub,ws_sub,ws_mul,ws_dot',ws_mul,h.1,h.2.1,h.2.2]

def rowCost (q : Fin t → Profile d b) (γ : Fin 8 → Fin t → ℝ) (μ : ℝ)
    (M : Fin 8 → Four) (D : Fin 8 → ℝ) (R : Fin t → Row) (i j k : Fin 8) :=
  ws (γ i) (fun z=>(R z).value (q z) μ (M j) (D j) (M k) (D k))

theorem row_grid (q : Fin t → Profile d b) (γ : Fin 8 → Fin t → ℝ) (μ : ℝ)
    (M : Fin 8 → Four) (D : Fin 8 → ℝ) (x : Arg) (R : Fin m → Fin t → Row)
    {w : Fin m → ℝ} (hs : ∑i,w i=1) (h : ∀z,InRows (q z) x (fun i=>R i z) w)
    (i j k : Fin 8) :
    gridCost q γ μ M D x i j k=ws w (fun l=>rowCost q γ μ M D (R l) i j k) := by
  unfold gridCost rowCost
  rw [interchange w]
  exact congrArg (ws (γ i)) (funext (fun z=>row_value hs (h z) _ _ _ _ _))

theorem ws_sum {ι : Type} [Fintype ι] (w : Fin m → ℝ) (f : ι → Fin m → ℝ) :
    (∑i,ws w (f i))=ws w (fun k=>∑i,f i k) := by
  simp only [ws,Finset.mul_sum]
  rw [Finset.sum_comm]

def RowPass (q : Fin t → Profile d b) (γ : Fin 8 → Fin t → ℝ) (μ : ℝ)
    (F : Fin 4 → ℝ → Point) (a c : ℝ) (r s : ℕ) (R : Fin t → Row) :=
  ∀(j : Fin (r+3) → Fin 4) (u : Fin (s+3) → Fin 2),
    0<∑π : Equiv.Perm (Fin (r+3)),∑σ : Equiv.Perm (Fin (s+3)),
      rowCost q γ μ (fun k=>asMass (onGrid a c F k)) (heights a c) R
        (slot (j (π 0)) (u (σ 0))) (slot (j (π 1)) (u (σ 1))) (slot (j (π 2)) (u (σ 2)))

theorem grid_of_rows {q : Fin t → Profile d b} {γ : Fin 8 → Fin t → ℝ} {μ a c : ℝ}
    {F : Fin 4 → ℝ → Point} (R : Fin 8 → Fin m → Fin t → Row)
    (h : ∀x : Arg, ∃l : Fin 8, ∃w : Fin m → ℝ, (∀i,0≤w i) ∧ (∑i,w i=1) ∧
      ∀z,InRows (q z) x (fun i=>R l i z) w)
    (hp : ∀l i,RowPass q γ μ F a c r s (R l i)) :
    GridPass q γ μ F a c r s := by
  intro x j u
  obtain ⟨l,w,hw,hs,hq⟩ := h x
  simp_rw [row_grid q γ μ _ _ x (R l) hs hq,ws_sum]
  exact ws_pos hw hs (fun i=>hp l i j u)

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.grid_of_rows
