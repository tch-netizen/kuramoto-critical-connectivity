import DirectionalBoxes

noncomputable section
namespace KuramotoCore.Round12.Hull

def Box (p : ℝ→ℝ→ℝ) (a b c d m : ℕ) : Prop :=
  ∀x y : ℝ, a≤m*x → m*x≤b → c≤m*y → m*y≤d → 0≤p x y

def axis (a b m : ℕ) (t : ℝ) := (a*(1-t)+b*t)/m

def side (flip : Bool) (a b : ℕ) := if flip then b else a

def segment (a b m : ℕ) (flip : Bool) := axis (side flip a b) (side flip b a) m

def radialValue (p : ℝ→ℝ→ℝ) (a b c d m : ℕ) (fx fy swap : Bool) (s t : ℝ) :=
  p (segment a b m fx (if swap then s*t else s))
    (segment c d m fy (if swap then s else s*t))

def Radial (p : ℝ→ℝ→ℝ) (a b c d m : ℕ) (fx fy swap : Bool) (l h n : ℕ) : Prop :=
  ∀s t : ℝ, 0≤s → s≤1 → l≤n*t → n*t≤h → 0≤radialValue p a b c d m fx fy swap s t

variable {p : ℝ→ℝ→ℝ} {a b c d m l h n : ℕ} {fx fy swap : Bool}

theorem Box.vert {k : ℕ} (hl : Box p a k c d m) (hr : Box p k b c d m) :
    Box p a b c d m := by
  intro x y ha hb hc hd
  rcases le_total ((m:ℝ)*x) k with h|h
  · exact hl x y ha h hc hd
  · exact hr x y h hb hc hd

theorem Box.horiz {k : ℕ} (hl : Box p a b c k m) (hr : Box p a b k d m) :
    Box p a b c d m := by
  intro x y ha hb hc hd
  rcases le_total ((m:ℝ)*y) k with h|h
  · exact hl x y ha hb hc h
  · exact hr x y ha hb h hd

theorem Radial.split {k : ℕ} (hl : Radial p a b c d m fx fy swap l k n)
    (hr : Radial p a b c d m fx fy swap k h n) :
    Radial p a b c d m fx fy swap l h n := by
  intro s t hs hs' ht ht'
  rcases le_total ((n:ℝ)*t) k with hu|hu
  · exact hl s t hs hs' ht hu
  · exact hr s t hs hs' hu ht'

theorem axis_exists (hm : 0<m) {x : ℝ} (ha : a≤m*x) (hb : m*x≤b) :
    ∃t : ℝ, 0≤t ∧ t≤1 ∧ axis a b m t=x := by
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  rcases lt_or_eq_of_le (ha.trans hb) with h|h
  · have hq := sub_pos.mpr h
    refine ⟨(m*x-a)/(b-a),div_nonneg (sub_nonneg.mpr ha) hq.le,
      (div_le_one hq).mpr (sub_le_sub_right hb _),?_⟩
    unfold axis
    field_simp
    ring
  · refine ⟨0,le_rfl,zero_le_one,?_⟩
    rw [axis,div_eq_iff hp.ne']
    linarith only [ha,hb,h]

theorem segment_exists (hm : 0<m) {x : ℝ} (ha : a≤m*x) (hb : m*x≤b) (f : Bool) :
    ∃t : ℝ, 0≤t ∧ t≤1 ∧ segment a b m f t=x := by
  obtain ⟨t,ht,ht',h⟩ := axis_exists hm ha hb
  cases f
  · exact ⟨t,ht,ht',h⟩
  · refine ⟨1-t,sub_nonneg.mpr ht',by linarith only [ht],?_⟩
    change axis b a m (1-t)=x
    rw [← h]
    unfold axis
    ring

theorem ratio_exists {s t : ℝ} (ht : 0≤t) (h : t≤s) :
    ∃ r : ℝ, 0≤r ∧ r≤1 ∧ s*r=t := by
  rcases lt_or_eq_of_le (ht.trans h) with hs|hs
  · exact ⟨t/s,div_nonneg ht hs.le,(div_le_one hs).mpr h,mul_div_cancel₀ _ hs.ne'⟩
  · exact ⟨0,le_rfl,zero_le_one,by linarith only [ht,h,hs]⟩

theorem Box.radial (hm : 0<m) (hn : 0<n)
    (hu : Radial p a b c d m fx fy false 0 n n)
    (hv : Radial p a b c d m fx fy true 0 n n) : Box p a b c d m := by
  intro x y ha hb hc hd
  obtain ⟨s,hs,hs',hx⟩ := segment_exists hm ha hb fx
  obtain ⟨t,ht,ht',hy⟩ := segment_exists hm hc hd fy
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rcases le_total t s with he|he
  · obtain ⟨r,hr,hr',h⟩ := ratio_exists ht he
    have hq := hu s r hs hs' (by simp; positivity) (mul_le_of_le_one_right hn'.le hr')
    simpa only [radialValue,Bool.false_eq_true,if_false,h,hx,hy] using hq
  · obtain ⟨r,hr,hr',h⟩ := ratio_exists hs he
    have hq := hv t r ht ht' (by simp; positivity) (mul_le_of_le_one_right hn'.le hr')
    simpa only [radialValue,if_true,h,hx,hy] using hq

theorem project_exists {s : ℝ} (hs : 0≤s) (hu : s<1) :
    ∃X : ℝ, 0≤X ∧ X/(1+X)=s := by
  have hp := sub_pos.mpr hu
  refine ⟨s/(1-s),div_nonneg hs hp.le,?_⟩
  have h1 : 0<1+s/(1-s) := by positivity
  rw [div_eq_iff h1.ne']
  field_simp

theorem unit_square (hc : Continuous (Function.uncurry p))
    (h : ∀X Y : ℝ, 0≤X → 0≤Y → 0≤p (X/(1+X)) (Y/(1+Y))) :
    ∀s t : ℝ, 0≤s → s≤1 → 0≤t → t≤1 → 0≤p s t := by
  intro s t hs hs' ht ht'
  have hc₁ : Continuous (fun u=>p u t) := hc.comp (continuous_id.prodMk continuous_const)
  refine Directional.close_Ico zero_lt_one hc₁ ?_ s hs hs'
  intro u hu hu'
  have hc₂ : Continuous (fun v=>p u v) := hc.comp (continuous_const.prodMk continuous_id)
  refine Directional.close_Ico zero_lt_one hc₂ ?_ t ht ht'
  intro v hv hv'
  obtain ⟨X,hX,rfl⟩ := project_exists hu hu'
  obtain ⟨Y,hY,rfl⟩ := project_exists hv hv'
  exact h X Y hX hY

end KuramotoCore.Round12.Hull
end

#print axioms KuramotoCore.Round12.Hull.Box.radial
#print axioms KuramotoCore.Round12.Hull.unit_square
