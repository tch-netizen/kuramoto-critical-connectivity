import SectorCells

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current
variable {D x y z : ℝ}

def between (p r s : Point) : Prop :=
  ∃t : ℝ, 0<t ∧ t<1 ∧ s.x=(1-t)*p.x+t*r.x ∧ s.y=(1-t)*p.y+t*r.y ∧
    s.z=(1-t)*p.z+t*r.z

theorem Tetra.split {p q r s u : Point} (h : Tetra p q r s x y z) (hu : between p r u) :
    Tetra p q u s x y z ∨ Tetra u q r s x y z := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,he,hx,hy,hz⟩ := h
  obtain ⟨t,ht,ht',hu,hv,hw⟩ := hu
  rcases le_total (c/t) (a/(1-t)) with h₁|h₁
  · let w := c/t
    have hp : 0≤w := div_nonneg hc ht.le
    have h₂ : w*(1-t)≤a := (le_div_iff₀ (sub_pos.mpr ht')).mp h₁
    have h₃ : w*t=c := div_mul_cancel₀ _ ht.ne'
    refine Or.inl ⟨a-w*(1-t),b,w,d,sub_nonneg.mpr h₂,hb,hp,hd,
      by linarith only [he,h₃],?_,?_,?_⟩
    · rw [hu]; linarith only [hx,congrArg (fun v=>v*r.x) h₃]
    · rw [hv]; linarith only [hy,congrArg (fun v=>v*r.y) h₃]
    · rw [hw]; linarith only [hz,congrArg (fun v=>v*r.z) h₃]
  · let w := a/(1-t)
    have hp : 0≤w := div_nonneg ha (sub_nonneg.mpr ht'.le)
    have h₂ : w*t≤c := (le_div_iff₀ ht).mp h₁
    have h₃ : w*(1-t)=a := div_mul_cancel₀ _ (sub_pos.mpr ht').ne'
    refine Or.inr ⟨w,b,c-w*t,d,hp,hb,sub_nonneg.mpr h₂,hd,
      by linarith only [he,h₃],?_,?_,?_⟩
    · rw [hu]; linarith only [hx,congrArg (fun v=>v*p.x) h₃]
    · rw [hv]; linarith only [hy,congrArg (fun v=>v*p.y) h₃]
    · rw [hw]; linarith only [hz,congrArg (fun v=>v*p.z) h₃]

def R : Point := ⟨247/10000,247/10000,0⟩
def S : Point := ⟨4568/100000,0,-4568/100000⟩

theorem split_R (hd : 0≤D) : between B (M D) R := by
  have h : 0<X₂ D := by unfold X₂; positivity
  refine ⟨(494/10000)/X₂ D,by positivity,(div_lt_one h).mpr ?_,?_,?_,?_⟩
  · unfold X₂; linarith only [hd]
  all_goals dsimp [B,R,M]; field_simp <;> ring

theorem split_S (hd : 0≤D) : between B (E D) S := by
  have h : 0<X₂ D := by unfold X₂; positivity
  refine ⟨(4568/100000)/X₂ D,by positivity,(div_lt_one h).mpr ?_,?_,?_,?_⟩
  · unfold X₂; linarith only [hd]
  all_goals dsimp [B,S,E]; field_simp <;> ring

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.Tetra.split
