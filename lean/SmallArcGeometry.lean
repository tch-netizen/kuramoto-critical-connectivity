import SmallArcCells
import SectorWeights

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current SectorTrial

variable {p q r s u : Point} {x y z : ℝ}

def middle (p r : Point) : Point := ⟨(p.x+r.x)/2,(p.y+r.y)/2,(p.z+r.z)/2⟩

theorem mid_between (p r : Point) : between p r (middle p r) := by
  refine ⟨1/2,by norm_num,by norm_num,?_,?_,?_⟩
  all_goals dsimp [middle]; ring

theorem star_between {a : ℝ} (h : ρ<a) : between B (low a) star := by
  have hp := rho_bounds.1
  have ha := hp.trans h
  refine ⟨ρ/a,div_pos hp ha,(div_lt_one ha).mpr h,?_,?_,?_⟩
  all_goals simp [star,low,B,div_mul_cancel₀ _ ha.ne']

private theorem swap_13 (h : Tetra p q r s x y z) : Tetra r q p s x y z := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,he,hx,hy,hz⟩ := h
  exact ⟨c,b,a,d,hc,hb,ha,hd,by linarith only [he],by linarith only [hx],
    by linarith only [hy],by linarith only [hz]⟩

private theorem swap_14 (h : Tetra p q r s x y z) : Tetra s q r p x y z := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,he,hx,hy,hz⟩ := h
  exact ⟨d,b,c,a,hd,hb,hc,ha,by linarith only [he],by linarith only [hx],
    by linarith only [hy],by linarith only [hz]⟩

private theorem swap_12 (h : Tetra p q r s x y z) : Tetra q p r s x y z := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,he,hx,hy,hz⟩ := h
  exact ⟨b,a,c,d,hb,ha,hc,hd,by linarith only [he],by linarith only [hx],
    by linarith only [hy],by linarith only [hz]⟩

theorem split_low (h : Tetra p q r s x y z) (hu : between s r u) :
    Tetra p q u s x y z ∨ Tetra p q u r x y z := by
  rcases (swap_14 h).split hu with h₁|h₁
  · exact Or.inl (swap_14 h₁)
  · exact Or.inr (swap_14 (swap_13 h₁))

theorem split_center (h : Tetra p q r s x y z) :
    Tetra p (middle q r) r s x y z ∨ Tetra p q (middle q r) s x y z := by
  rcases (swap_12 h).split (mid_between q r) with h₁|h₁
  · exact Or.inr (swap_12 h₁)
  · exact Or.inl (swap_12 h₁)

def midS := middle equal star
def topS := middle peak star

/-- Order c00, c01, c10–c13, c21, c23, c24–c27. -/
def nodes : Fin 12 → Fin 4 → Point :=
  ![![high side,pole,star,B],![high side,pole,star,low side],
    ![high short,midS,star,B],![high short,equal,midS,B],
    ![high short,midS,star,low long],![high short,equal,midS,low long],
    ![peak,equal,midS,B],![peak,equal,midS,low long],
    ![topS,midS,star,B],![topS,midS,star,low long],
    ![peak,midS,topS,B],![peak,midS,topS,low long]]

theorem in_nodes {n : ℕ} {G : Graph n} {D : ℝ} (h : Residual G D x y z)
    (hd : D≤5/1000) :
    ∃i,Tetra (nodes i 0) (nodes i 1) (nodes i 2) (nodes i 3) x y z := by
  have ht := star_between (show ρ<long by linarith only [rho_bounds.2,long_ge])
  rcases cells h hd with hu|hu|hu
  · rcases split_low hu (star_between (by linarith only [rho_bounds.2,side_ge])) with a|a
    · exact ⟨0,a⟩
    · exact ⟨1,a⟩
  · rcases split_low hu ht with a|a
    · rcases split_center a with b|b
      · exact ⟨2,b⟩
      · exact ⟨3,b⟩
    · rcases split_center a with b|b
      · exact ⟨4,b⟩
      · exact ⟨5,b⟩
  · rcases split_low hu ht with a|a
    · rcases split_center a with b|b
      · rcases b.split (mid_between peak star) with c|c
        · exact ⟨10,c⟩
        · exact ⟨8,c⟩
      · exact ⟨6,b⟩
    · rcases split_center a with b|b
      · rcases b.split (mid_between peak star) with c|c
        · exact ⟨11,c⟩
        · exact ⟨9,c⟩
      · exact ⟨7,b⟩

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.in_nodes
