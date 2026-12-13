import RaysChecklist
import RaySignSound

noncomputable section
namespace KuramotoCore.Round12.Rays
open SectorTrial hiding E
open Current Hull Arc.Digits

theorem checker_sound : Sound := by
  intro q f h x y hx hx' hy hy'
  exact RaySign.sound h hx hx' hy hy'

theorem pass_sheet {p : Raw} (h : Signs p → p.sheet.RationalTests) (hc : Checked p) :
    p.sheet.RationalTests :=
  h (signs_of_checked checker_sound hc)

theorem eight_profiles {p : Fin 8 → Raw}
    (h0 : (p 0).sheet.RationalTests) (h1 : (p 1).sheet.RationalTests)
    (h2 : (p 2).sheet.RationalTests) (h3 : (p 3).sheet.RationalTests)
    (h4 : (p 4).sheet.RationalTests) (h5 : (p 5).sheet.RationalTests)
    (h6 : (p 6).sheet.RationalTests) (h7 : (p 7).sheet.RationalTests) :
    ∀i,(p i).sheet.RationalTests := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

end KuramotoCore.Round12.Rays
end

#print axioms KuramotoCore.Round12.Rays.checker_sound
#print axioms KuramotoCore.Round12.Rays.pass_sheet
#print axioms KuramotoCore.Round12.Rays.eight_profiles
