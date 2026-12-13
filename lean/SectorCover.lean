import SectorCells

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current

variable {D x y z : ℝ}

theorem side_cells (hd : 0≤D) (hx : 0≤x) (hy : 0≤y) (hz : -Z D≤z)
    (hs : z≤-(x+y)) (hf : y/Y₂ D+x/X₂ D<1) : Cells D x y z := by
  have hX : 0<X₂ D := by unfold X₂; positivity
  have hY : 0<Y₂ D := by unfold Y₂; positivity
  have hZ : 0<Z D := by unfold Z; positivity
  have h₁ : 0<Z D-Y₂ D := by unfold Z Y₂; linarith only [hd]
  have h₂ : 0<Z D-X₂ D := by unfold Z X₂; linarith only [hd]
  let b := y/Y₂ D
  let c := x/X₂ D
  let a := 1-b-c
  have hb : 0≤b := div_nonneg hy hY.le
  have hc : 0≤c := div_nonneg hx hX.le
  have ha : 0≤a := by
    have he : b+c<1 := hf
    unfold a
    linarith only [he]
  have hw : a+b+c=1 := by unfold a; ring
  have ha' : a*Z D+b*Z D+c*Z D=Z D := by rw [←add_mul,←add_mul,hw,one_mul]
  have hb' : b*Y₂ D=y := div_mul_cancel₀ _ hY.ne'
  have hc' : c*X₂ D=x := div_mul_cancel₀ _ hX.ne'
  refine Or.inr (Or.inr ?_)
  rcases le_total (-(x+y)-z) (a*Z D) with hp|hp
  · let u := (-(x+y)-z)/Z D
    have hu : 0≤u := div_nonneg (sub_nonneg.mpr hs) hZ.le
    have ht : u≤a := (div_le_iff₀ hZ).mpr hp
    have he : u*Z D= -(x+y)-z := div_mul_cancel₀ _ hZ.ne'
    refine Or.inl ⟨a-u,b,c,u,sub_nonneg.mpr ht,hb,hc,hu,by linarith only [hw],?_,?_,?_⟩
    all_goals dsimp [B,H₁,E,P]; linarith only [hb',hc',he]
  rcases le_total (-(x+y)-z-a*Z D) (b*(Z D-Y₂ D)) with hq|hq
  · let u := (-(x+y)-z-a*Z D)/(Z D-Y₂ D)
    have hu : 0≤u := div_nonneg (sub_nonneg.mpr hp) h₁.le
    have ht : u≤b := (div_le_iff₀ h₁).mpr hq
    have he : u*(Z D-Y₂ D)= -(x+y)-z-a*Z D := div_mul_cancel₀ _ h₁.ne'
    refine Or.inr (Or.inl ⟨b-u,c,a,u,sub_nonneg.mpr ht,hc,ha,hu,
      by linarith only [hw],?_,?_,?_⟩)
    all_goals dsimp [H₁,E,P,U]; linarith only [hb',hc',he]
  · let u := (-(x+y)-z-a*Z D-b*(Z D-Y₂ D))/(Z D-X₂ D)
    have hu : 0≤u := div_nonneg (sub_nonneg.mpr hq) h₂.le
    have ht : u≤c := (div_le_iff₀ h₂).mpr (by linarith only [ha',hb',hc',hz])
    have he : u*(Z D-X₂ D)= -(x+y)-z-a*Z D-b*(Z D-Y₂ D) :=
      div_mul_cancel₀ _ h₂.ne'
    refine Or.inr (Or.inr ⟨c-u,a,b,u,sub_nonneg.mpr ht,ha,hb,hu,
      by linarith only [hw],?_,?_,?_⟩)
    all_goals dsimp [E,P,U,V]; linarith only [hb',hc',he]

theorem cells_of_refined (hd : 0≤D) (hp : Polytope D x y z) (hr : Refined D x y z) :
    Cells D x y z := by
  obtain ⟨hx,hy,ho,hz,_⟩ := hp
  rcases hr with ⟨hs,hf⟩|⟨hs,hf⟩
  · exact central_cells hd hy ho hs hf
  · exact side_cells hd hx hy (abs_le.mp hz).1 hs hf

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.cells_of_refined
