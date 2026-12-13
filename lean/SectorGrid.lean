import SectorProduct

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current

variable {m n r s l d b t : ℕ}

def gridCost (q : Fin t → Profile d b) (γ : Fin l → Fin t → ℝ) (μ : ℝ)
    (M : Fin l → Four) (D : Fin l → ℝ) (x : Arg) (i j k : Fin l) :=
  ws (γ i) (fun z=>(q z).cross μ x (M j) (D j) (M k) (D k))

theorem mix_grid (q : Fin t → Profile d b) (γ : Fin l → Fin t → ℝ) (μ : ℝ)
    (M : Fin l → Four) (D : Fin l → ℝ) (x : Arg)
    {α : Fin l → ℝ} (h : ∑i,α i=1) :
    mix α (gridCost q γ μ M D x)=
      ws (fun z=>ws α (fun i=>γ i z)) (fun z=>(q z).score μ (ws α D) (blend α M) x) := by
  have h₁ (i : Fin l) :
      ws α (fun j=>ws α (gridCost q γ μ M D x i j)) =
      ws (γ i) (fun z=>(q z).score μ (ws α D) (blend α M) x) := by
    unfold gridCost
    have h₂ (j : Fin l) :
        ws α (fun k=>ws (γ i) (fun z=>(q z).cross μ x (M j) (D j) (M k) (D k))) =
        ws (γ i) (fun z=>ws α (fun k=>(q z).cross μ x (M j) (D j) (M k) (D k))) :=
      interchange _ _ _
    simp_rw [h₂]
    rw [interchange]
    apply congrArg (ws (γ i))
    funext z
    exact score_identity _ _ _ h M D
  unfold mix
  simp_rw [h₁]
  unfold ws
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

/-- Simultaneous product interpolation and compression by a common
    library of price profiles. The last hypothesis is purely scalar. -/
theorem represents_of_grid (q : Fin t → Profile d b) (h : ∀z,(q z).Valid)
    (γ : Fin l → Fin t → ℝ) (hγ : ∀i z,0≤γ i z)
    {μ : ℝ} (M : Fin l → Four) (D : Fin l → ℝ)
    {w : Fin m → ℝ} {v : Fin n → ℝ}
    (hw : ∀i,0≤w i) (hs : ∑i,w i=1) (hv : ∀i,0≤v i) (ht : ∑i,v i=1)
    (α : Fin l → ℝ) (e : Fin m → Fin n → Fin l)
    (he : ∀f : Fin l → ℝ,ws α f=ws w (fun i=>ws v (fun a=>f (e i a))))
    (hp : ∀(x : Arg) (a : Fin (r+3) → Fin m) (u : Fin (s+3) → Fin n),
      0<∑π : Equiv.Perm (Fin (r+3)),∑σ : Equiv.Perm (Fin (s+3)),
        gridCost q γ μ M D x (e (a (π 0)) (u (σ 0))) (e (a (π 1)) (u (σ 1)))
          (e (a (π 2)) (u (σ 2)))) :
    Represents t d b μ (ws α D) (blend α M) := by
  have ha : ∑i,α i=1 := by
    have hu := he (fun _=>1)
    simp_rw [ws_const ht,ws_const hs] at hu
    simpa [ws] using hu
  apply represents_of_profiles q h (fun z=>ws α (fun i=>γ i z))
  · intro z
    rw [he]
    exact Finset.sum_nonneg (fun i _=>mul_nonneg (hw i)
      (Finset.sum_nonneg (fun j _=>mul_nonneg (hv j) (hγ (e i j) z))))
  intro x
  have hm := product_test hw hs hv ht α e he (gridCost q γ μ M D x) (hp x)
  rw [mix_grid q γ μ M D x ha] at hm
  exact hm

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.represents_of_grid
