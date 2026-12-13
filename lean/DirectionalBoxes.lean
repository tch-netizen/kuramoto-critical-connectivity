import ArcRadix

open scoped BigOperators
noncomputable section
namespace KuramotoCore.Round12.Directional
open Arc.Digits

def Box (p : ℝ → ℝ → ℝ) (a b c d : ℕ) : Prop :=
  ∀ u v : ℝ, a≤32*(u+1) → 32*(u+1)<b → c≤32*v → 32*v<d → 0≤p u v

variable {p : ℝ → ℝ → ℝ} {a b c d : ℕ}

theorem Box.vert {k : ℕ} (hl : Box p a k c d) (hr : Box p k b c d) :
    Box p a b c d := by
  intro u v ha hb hc hd
  rcases lt_or_ge (32*(u+1)) (k:ℝ) with h|h
  · exact hl u v ha h hc hd
  · exact hr u v h hb hc hd

theorem Box.horiz {k : ℕ} (hl : Box p a b c k) (hr : Box p a b k d) :
    Box p a b c d := by
  intro u v ha hb hc hd
  rcases lt_or_ge (32*v) (k:ℝ) with h|h
  · exact hl u v ha hb hc h
  · exact hr u v ha hb h hd

theorem close_Ico {f : ℝ → ℝ} {a b : ℝ} (hab : a<b)
    (hc : Continuous f) (hf : ∀z, a≤z → z<b → 0≤f z) :
    ∀z,a≤z → z≤b → 0≤f z := by
  have hs : Set.Ico a b ⊆ {z | 0≤f z} := fun z hz=>hf z hz.1 hz.2
  have hp := closure_minimal hs (isClosed_le continuous_const hc)
  rw [closure_Ico hab.ne] at hp
  exact fun z h₁ h₂=>hp ⟨h₁,h₂⟩

theorem Box.square (h : Box p 0 64 0 32)
    (hu : ∀v,Continuous (fun u=>p u v)) (hv : ∀u,Continuous (fun v=>p u v))
    (hs : ∀u v,p (-u) (-v)=p u v)
    {u v : ℝ} (h₁ : |u|≤1) (h₂ : |v|≤1) : 0≤p u v := by
  have hh (x y : ℝ) (hx : |x|≤1) (hy : 0≤y) (hy' : y≤1) : 0≤p x y := by
    refine close_Ico (by norm_num : (0:ℝ)<1) (hv x) ?_ y hy hy'
    intro z hz hz'
    refine close_Ico (by norm_num : (-1:ℝ)<1) (hu z) ?_ x (abs_le.mp hx).1 (abs_le.mp hx).2
    intro w hw hw'
    apply h <;> norm_num <;> linarith
  rcases le_total 0 v with hv'|hv'
  · exact hh u v h₁ hv' (abs_le.mp h₂).2
  · rw [← hs]
    exact hh _ _ (by simpa using h₁ : |-u|≤1) (neg_nonneg.mpr hv') (by linarith [(abs_le.mp h₂).1])

def patch (e : E → E → E → E → E) (a b c d : ℕ) : E :=
  e (E.lit a+E.lit b*E.x-32*(1+E.x)) (E.lit c+E.lit d*E.y)
    (32*(1+E.x)) (32*(1+E.y))

theorem mapped {x a b : ℝ} (ha : a≤x) (hb : x<b) :
    ∃ t : ℝ, 0≤t ∧ a+b*t=x*(1+t) := by
  refine ⟨(x-a)/(b-x),div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.le),?_⟩
  have hn := (sub_pos.mpr hb).ne'
  field_simp
  ring

def Implements (e : E → E → E → E → E) (p : ℝ → ℝ → ℝ) : Prop :=
  ∀ (xx yy s t : E) (X Y u v U V : ℝ),
    E.val X Y xx=U*u → E.val X Y yy=V*v → E.val X Y s=U → E.val X Y t=V →
    E.val X Y (e xx yy s t)=U^6*V^6*p u v

theorem box_checked {e : E → E → E → E → E} (he : Implements e p)
    (ht : E.check (2^256) 7 49 (patch e a b c d)) : Box p a b c d := by
  intro u v ha hb hc hd
  obtain ⟨X,hX,hx⟩ := mapped ha hb
  obtain ⟨Y,hY,hy⟩ := mapped hc hd
  have h := E.sound ht hX hY
  unfold patch at h
  rw [he _ _ _ _ X Y u v (32*(1+X)) (32*(1+Y))] at h
  · exact nonneg_of_mul_nonneg_right h (by positivity)
  · norm_num
    linarith only [hx]
  · norm_num
    linarith only [hy]
  · norm_num
  · norm_num

end KuramotoCore.Round12.Directional
end

#print axioms KuramotoCore.Round12.Directional.Box.square
