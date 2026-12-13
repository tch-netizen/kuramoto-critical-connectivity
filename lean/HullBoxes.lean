import HullBoxGeometry

noncomputable section
namespace KuramotoCore.Round12.Hull
open Arc.Digits

def Implements (e : E→E→E→E→E) (p : ℝ→ℝ→ℝ) : Prop :=
  ∀(u v w z : E) (X Y x y : ℝ),
    0<E.val X Y v → 0<E.val X Y z →
    E.val X Y u=x*E.val X Y v → E.val X Y w=y*E.val X Y z →
    E.val X Y (e u v w z)=(E.val X Y v)^24*(E.val X Y z)^24*p x y

def line (a b m : ℕ) (t : E) : E × E :=
  (E.lit a+E.lit b*t,E.lit m*(1+t))

def segRay (a b m l h n : ℕ) : E × E :=
  (E.lit a*(E.lit n*(1+E.y)+E.x*(E.lit (n-l)+E.lit (n-h)*E.y))+
    E.lit b*E.x*(E.lit l+E.lit h*E.y),
   E.lit m*E.lit n*(1+E.x)*(1+E.y))

def usePatch (e : E→E→E→E→E) (U V : E × E) := e U.1 U.2 V.1 V.2

def patch (e : E→E→E→E→E) (a b c d m : ℕ) :=
  usePatch e (line a b m E.x) (line c d m E.y)

def radialPatch (e : E→E→E→E→E) (a b c d m : ℕ) (fx fy swap : Bool) (l h n : ℕ) :=
  let a' := side fx a b
  let b' := side fx b a
  let c' := side fy c d
  let d' := side fy d c
  if swap then usePatch e (segRay a' b' m l h n) (line c' d' m E.x)
  else usePatch e (line a' b' m E.x) (segRay c' d' m l h n)

def Ratio (X Y : ℝ) (U : E × E) (x : ℝ) :=
  0<E.val X Y U.2 ∧ E.val X Y U.1=x*E.val X Y U.2

variable {p : ℝ→ℝ→ℝ} {e : E→E→E→E→E}
  {a b c d m l h n B width count : ℕ} {fx fy swap : Bool}

theorem line_ratio (a b : ℕ) (hm : 0<m) {X Y : ℝ} (t : E) (ht : 0<E.val X Y t+1) :
    Ratio X Y (line a b m t) (axis a b m (E.val X Y t/(1+E.val X Y t))) := by
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  have hv : 0<1+E.val X Y t := by linarith only [ht]
  simp only [Ratio,line,E.val_add,E.val_mul,E.val_num,E.val_lit,Nat.cast_one,axis]
  refine ⟨mul_pos hp hv,?_⟩
  field_simp
  ring_nf
  simp

theorem ray_ratio (a b : ℕ) (hm : 0<m) (hn : 0<n) (hl : l≤n) (hh : h≤n)
    {X Y : ℝ} (hX : 0≤X) (hY : 0≤Y) :
    Ratio X Y (segRay a b m l h n) (axis a b m ((X/(1+X))*axis l h n (Y/(1+Y)))) := by
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  have hq : (0:ℝ)<n := by exact_mod_cast hn
  simp only [Ratio,segRay,E.val_add,E.val_mul,E.val_num,E.val_lit,Nat.cast_one,E.val_x,E.val_y,
    Nat.cast_sub hl,Nat.cast_sub hh,axis]
  refine ⟨by positivity,?_⟩
  field_simp
  ring

theorem Implements.sign (he : Implements e p) {U V : E × E} {X Y x y : ℝ}
    (hu : Ratio X Y U x) (hv : Ratio X Y V y) (hX : 0≤X) (hY : 0≤Y)
    (ht : E.check B width count (usePatch e U V)) : 0≤p x y := by
  have hq := E.sound ht hX hY
  rw [usePatch,he _ _ _ _ X Y x y hu.1 hv.1 hu.2 hv.2] at hq
  exact nonneg_of_mul_nonneg_right hq (mul_pos (pow_pos hu.1 _) (pow_pos hv.1 _))

theorem Box.checked (he : Implements e p) (hc : Continuous (Function.uncurry p)) (hm : 0<m)
    (ht : E.check B width count (patch e a b c d m)) : Box p a b c d m := by
  intro x y ha hb hu hv
  obtain ⟨s,hs,hs',rfl⟩ := axis_exists hm ha hb
  obtain ⟨t,ht',ht'',rfl⟩ := axis_exists hm hu hv
  let g := fun s t=>p (axis a b m s) (axis c d m t)
  have hg : Continuous (Function.uncurry g) := by
    apply hc.comp (f:=fun q : ℝ×ℝ => (axis a b m q.1,axis c d m q.2))
    unfold axis
    fun_prop
  refine unit_square hg ?_ s t hs hs' ht' ht''
  intro X Y hX hY
  have hx : Ratio X Y (line a b m E.x) (axis a b m (X/(1+X))) :=
    line_ratio a b hm E.x (by rw [E.val_x]; positivity)
  have hy : Ratio X Y (line c d m E.y) (axis c d m (Y/(1+Y))) :=
    line_ratio c d hm E.y (by rw [E.val_y]; positivity)
  exact he.sign hx hy hX hY ht

theorem Radial.checked (he : Implements e p) (hc : Continuous (Function.uncurry p))
    (hm : 0<m) (hn : 0<n) (hl : l≤n) (hh : h≤n)
    (ht : E.check B width count (radialPatch e a b c d m fx fy swap l h n)) :
    Radial p a b c d m fx fy swap l h n := by
  intro s r hs hs' hr hr'
  obtain ⟨t,ht',ht'',rfl⟩ := axis_exists hn hr hr'
  let g := fun s t=>radialValue p a b c d m fx fy swap s (axis l h n t)
  have hg : Continuous (Function.uncurry g) := by
    apply hc.comp (f:=fun q : ℝ×ℝ =>
      (segment a b m fx (if swap then q.1*axis l h n q.2 else q.1),
       segment c d m fy (if swap then q.1 else q.1*axis l h n q.2)))
    unfold segment axis
    cases swap <;> simp only [Bool.false_eq_true,if_true,if_false] <;> fun_prop
  refine unit_square hg ?_ s t hs hs' ht' ht''
  intro X Y hX hY
  have hx (a b : ℕ) : Ratio X Y (line a b m E.x) (axis a b m (X/(1+X))) :=
    line_ratio a b hm E.x (by rw [E.val_x]; positivity)
  cases swap
  · exact he.sign (hx _ _) (ray_ratio _ _ hm hn hl hh hX hY) hX hY ht
  · exact he.sign (ray_ratio _ _ hm hn hl hh hX hY) (hx _ _) hX hY ht

end KuramotoCore.Round12.Hull
end

#print axioms KuramotoCore.Round12.Hull.Box.checked
#print axioms KuramotoCore.Round12.Hull.Radial.checked
