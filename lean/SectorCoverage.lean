import SectorCorners

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current

variable {r s t d b : ℕ}

def GridPass (q : Fin t → Profile d b) (γ : Fin 8 → Fin t → ℝ) (μ : ℝ)
    (F : Fin 4 → ℝ → Point) (a c : ℝ) (r s : ℕ) :=
  ∀(x : Arg) (j : Fin (r+3) → Fin 4) (u : Fin (s+3) → Fin 2),
    0<∑π : Equiv.Perm (Fin (r+3)),∑σ : Equiv.Perm (Fin (s+3)),
      gridCost q γ μ (fun k=>asMass (onGrid a c F k)) (heights a c) x
        (slot (j (π 0)) (u (σ 0))) (slot (j (π 1)) (u (σ 1))) (slot (j (π 2)) (u (σ 2)))

theorem tetra_of_grid (q : Fin t → Profile d b) (h : ∀i,(q i).Valid)
    (γ : Fin 8 → Fin t → ℝ) (hγ : ∀i k,0≤γ i k)
    (μ a c : ℝ) (hac : a<c)
    (F : Fin 4 → ℝ → Point) (hf : ∀i,AffineNode a c (F i))
    (hp : GridPass q γ μ F a c r s) {D x y z : ℝ} (ha : a≤D) (hc : D≤c)
    (hw : Tetra (F 0 D) (F 1 D) (F 2 D) (F 3 D) x y z) :
    Represents t d b μ D (boxes x y z) := by
  let u := (D-a)/(c-a)
  have hu : 0≤u := div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hac.le)
  have hu' : u≤1 := (div_le_one (sub_pos.mpr hac)).mpr (by linarith only [hc])
  have he : (1-u)*a+u*c=D := by
    have hh : u*(c-a)=D-a := div_mul_cancel₀ _ (sub_pos.mpr hac).ne'
    linarith only [hh]
  let v : Fin 2 → ℝ := ![1-u,u]
  have hv : ∀i,0≤v i := by
    intro i
    fin_cases i
    · exact sub_nonneg.mpr hu'
    · exact hu
  have ht : ∑i,v i=1 := by
    rw [Fin.sum_univ_two]
    change 1-u+u=1
    ring
  obtain ⟨w,hw',hs,hx,hy,hz⟩ := tetra_weights hw
  have hvec : ![F 0 D,F 1 D,F 2 D,F 3 D]=(fun i=>F i D) := by
    funext i
    fin_cases i <;> rfl
  rw [hvec] at hx hy hz
  have hD : ws (alpha w v) (heights a c)=D := (grid_heights a c u hs).trans he
  have hM : blend (alpha w v) (fun i=>asMass (onGrid a c F i))=boxes x y z := by
    rw [ws_coords (weight_sum hs ht)]
    unfold v
    rw [grid_average a c hu hu' w F Point.x (fun i=>(hf i).1),
      grid_average a c hu hu' w F Point.y (fun i=>(hf i).2.1),
      grid_average a c hu hu' w F Point.z (fun i=>(hf i).2.2),he,hx,hy,hz]
  rw [←hD,←hM]
  intro n θ j
  exact represents_of_grid q h γ hγ _ _ hw' hs hv ht _ slot (weight_order w v) hp θ j

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.tetra_of_grid
