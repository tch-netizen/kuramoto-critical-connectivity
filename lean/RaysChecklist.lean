import RaysPhysical
import RaySignCore

noncomputable section
namespace KuramotoCore.Round12.Rays
open SectorTrial hiding E
open Current Hull Arc.Digits

def Pass (p : Raw) (i j : Side) : Prop :=
  (∃q,RaySign.check q (form p false i j)) ∧ ∃q,RaySign.check q (form p true i j)

def Checked (p : Raw) : Prop := ∀i j,slot8 i≤slot8 j → Pass p i j

def Sound : Prop :=
  ∀(q : RaySign.Cert) (f : E),RaySign.check q f →
    ∀x y : ℝ,0≤x → x≤20711/50000 → 0≤y → y≤20711/50000 → 0≤E.val x y f

theorem signs_of_checked (h : Sound) {p : Raw} (hq : Checked p) : Signs p := by
  intro g i j hij
  obtain ⟨⟨q,h₁⟩,⟨r,h₂⟩⟩ := hq i j hij
  cases g
  · exact h q _ h₁
  · exact h r _ h₂

set_option maxHeartbeats 2600000

theorem checked_of_pass {p : Raw}
    (h00 : Pass p (0,false) (0,false))
    (h01 : Pass p (0,false) (0,true))
    (h02 : Pass p (0,false) (1,false))
    (h03 : Pass p (0,false) (1,true))
    (h04 : Pass p (0,false) (2,false))
    (h05 : Pass p (0,false) (2,true))
    (h06 : Pass p (0,false) (3,false))
    (h07 : Pass p (0,false) (3,true))
    (h11 : Pass p (0,true) (0,true))
    (h12 : Pass p (0,true) (1,false))
    (h13 : Pass p (0,true) (1,true))
    (h14 : Pass p (0,true) (2,false))
    (h15 : Pass p (0,true) (2,true))
    (h16 : Pass p (0,true) (3,false))
    (h17 : Pass p (0,true) (3,true))
    (h22 : Pass p (1,false) (1,false))
    (h23 : Pass p (1,false) (1,true))
    (h24 : Pass p (1,false) (2,false))
    (h25 : Pass p (1,false) (2,true))
    (h26 : Pass p (1,false) (3,false))
    (h27 : Pass p (1,false) (3,true))
    (h33 : Pass p (1,true) (1,true))
    (h34 : Pass p (1,true) (2,false))
    (h35 : Pass p (1,true) (2,true))
    (h36 : Pass p (1,true) (3,false))
    (h37 : Pass p (1,true) (3,true))
    (h44 : Pass p (2,false) (2,false))
    (h45 : Pass p (2,false) (2,true))
    (h46 : Pass p (2,false) (3,false))
    (h47 : Pass p (2,false) (3,true))
    (h55 : Pass p (2,true) (2,true))
    (h56 : Pass p (2,true) (3,false))
    (h57 : Pass p (2,true) (3,true))
    (h66 : Pass p (3,false) (3,false))
    (h67 : Pass p (3,false) (3,true))
    (h77 : Pass p (3,true) (3,true)) :
    Checked p := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  fin_cases i <;> cases s <;> fin_cases j <;> cases t
  · exact h00
  · exact h01
  · exact h02
  · exact h03
  · exact h04
  · exact h05
  · exact h06
  · exact h07
  · exact absurd h (by decide)
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact h44
  · exact h45
  · exact h46
  · exact h47
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact h55
  · exact h56
  · exact h57
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact h66
  · exact h67
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact h77

end KuramotoCore.Round12.Rays
end

#print axioms KuramotoCore.Round12.Rays.checked_of_pass
#print axioms KuramotoCore.Round12.Rays.signs_of_checked
