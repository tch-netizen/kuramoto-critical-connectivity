import ConeRootOrientation
import ConeAxis6975
import ConeSum6975
import ConeUpper6975
import ConeLower6975

namespace KuramotoCore.Round12.Cone.Moving
open Quartic Real

def frame10 (u v w z goal : Vec) : Fin 10 → Vec :=
  ![row5 1000000 0 0 0 0,row5 0 1000000 (-1000000) 0 0,row5 0 0 1000000 0 0,
    row5 1000000 0 0 0 (-1000000),row5 (-900000) 0 0 0 1000000,u,v,w,z,goal]

theorem frame10_nonneg {v : Fin 15 → ℝ} (h0 : v 0=1)
    (h₂ : 0≤v 2) (h₁ : v 2≤v 1) (hl : 9/10≤v 7) (hh : v 7<1)
    {t u w z goal : Vec} (ht : 0≤side t v) (hu : 0≤side u v) (hw : 0≤side w v)
    (hz : 0≤side z v) (hg : 0≤side goal v) :
    ∀a,0≤side (frame10 t u w z goal a) v := by
  intro a
  fin_cases a
  · change 0≤side (row5 1000000 0 0 0 0) v
    norm_num [side5,h0]
  · change 0≤side (row5 0 1000000 (-1000000) 0 0) v
    norm_num [side5]
    linarith only [h₁]
  · change 0≤side (row5 0 0 1000000 0 0) v
    norm_num [side5]
    linarith only [h₂]
  · change 0≤side (row5 1000000 0 0 0 (-1000000)) v
    norm_num [side5,h0]
    linarith only [hh]
  · change 0≤side (row5 (-900000) 0 0 0 1000000) v
    norm_num [side5,h0]
    linarith only [hl]
  · exact ht
  · exact hu
  · exact hw
  · exact hz
  · exact hg

theorem extAxis : ConeAxis6975.p.Z=frame10
    (row5 48000 (-1000000) 0 0 0)
    (row5 55000 (-1000000) (-1000000) 0 0)
    (row5 53200 (-1000000) (-600000) (-200000) 0)
    (row5 53200 (-600000) (-1000000) 200000 0)
    (row5 22100 1000000 0 0 (-66300)) := rfl

theorem extUpper : ConeUpper6975.p.Z=frame10
    (row5 (-22100) (-1000000) 0 0 66300)
    (row5 55000 (-1000000) (-1000000) 0 0)
    (row5 53200 (-1000000) (-600000) (-200000) 0)
    (row5 53200 (-600000) (-1000000) 200000 0)
    (row5 15840 1000000 600000 200000 (-63840)) := rfl

theorem extLower : ConeLower6975.p.Z=frame10
    (row5 (-22100) (-1000000) 0 0 66300)
    (row5 55000 (-1000000) (-1000000) 0 0)
    (row5 (-15840) (-1000000) (-600000) (-200000) 63840)
    (row5 53200 (-600000) (-1000000) 200000 0)
    (row5 15840 600000 1000000 (-200000) (-63840)) := rfl

theorem extSum : ConeSum6975.p.Z=frame10
    (row5 (-22100) (-1000000) 0 0 66300)
    (row5 55000 (-1000000) (-1000000) 0 0)
    (row5 (-15840) (-1000000) (-600000) (-200000) 63840)
    (row5 (-15840) (-600000) (-1000000) 200000 63840)
    (row5 5000 1000000 1000000 0 (-55000)) := rfl

end KuramotoCore.Round12.Cone.Moving
