import RaysCertified
import RayCell08Gram0to7
import RayCell08Checks0to1
import RayCell08Checks2to3
import RayCell08Checks4to5
import RayCell08Checks6to7

noncomputable section
namespace KuramotoCore.Round12.Rays.Cell08

theorem profiles : ∀i,(raw i).sheet.RationalTests :=
  eight_profiles (p:=raw)
    (pass_sheet (p:=p0) p0ready p0checked)
    (pass_sheet (p:=p1) p1ready p1checked)
    (pass_sheet (p:=p2) p2ready p2checked)
    (pass_sheet (p:=p3) p3ready p3checked)
    (pass_sheet (p:=p4) p4ready p4checked)
    (pass_sheet (p:=p5) p5ready p5checked)
    (pass_sheet (p:=p6) p6ready p6checked)
    (pass_sheet (p:=p7) p7ready p7checked)

end KuramotoCore.Round12.Rays.Cell08
end

#print axioms KuramotoCore.Round12.Rays.Cell08.profiles
