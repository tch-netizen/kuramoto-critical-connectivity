import SmallModelRoot

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open SmallSign SectorTrial

def massN : Coeff := 3+dCoeff
def invN : Coeff := ratioCoeff (1/N) 1 massN
    261418458726082727260000 261418458726082727280000
    (by norm_num [massN,dCoeff_val,N]) (by decide +kernel)

def siteRad : Coeff := Coeff.rat 5 6*(1-dCoeff)+Coeff.rat 2 75
def siteShort : Coeff := 2*Coeff.rat 448 1000*siteRad*invN
def siteLong : Coeff := 2*Coeff.rat 57 100*siteRad*invN
def siteSide : Coeff := Coeff.rat 188 1000*invN
def siteDepth : Coeff := Coeff.rat 98 100*invN
def siteRho : Coeff := (1-dCoeff)*invN

theorem massN_val : massN.val=N := by norm_num [massN,dCoeff_val,N]
theorem invN_val : invN.val=1/N := rfl

theorem siteRad_val : siteRad.val=rad := by
  norm_num [siteRad,dCoeff_val,rad]
  ring

theorem siteShort_val : siteShort.val=short := by
  norm_num [siteShort,siteRad_val,invN_val,short,div_eq_mul_inv]

theorem siteLong_val : siteLong.val=long := by
  norm_num [siteLong,siteRad_val,invN_val,long,div_eq_mul_inv]

theorem siteSide_val : siteSide.val=side := by
  norm_num [siteSide,invN_val,side,div_eq_mul_inv]

theorem siteDepth_val : siteDepth.val=depth := by
  norm_num [siteDepth,invN_val,depth,div_eq_mul_inv]

theorem siteRho_val : siteRho.val=ρ := by
  norm_num [siteRho,dCoeff_val,invN_val,ρ,div_eq_mul_inv]

structure Site where
  x : Coeff
  y : Coeff
  z : Coeff

def Site.point (v : Site) : Point := ⟨v.x.val,v.y.val,v.z.val⟩

def Site.masses (v : Site) : Fin 4 → Coeff := fun i=>
  massN*(![1+2*v.x+v.z,1+2*v.y-v.z,1-2*v.x+v.z,1-2*v.y-v.z] i*Coeff.rat 1 4)

theorem Site.masses_val (v : Site) (k : Fin 4) :
    (v.masses k).val=vertex v.point k := by
  fin_cases k <;> norm_num [masses,massN_val,vertex,asMass,Current.boxes,point] <;>
    left <;> ring

def Site.mid (v w : Site) : Site :=
  ⟨(v.x+w.x)*Coeff.rat 1 2,(v.y+w.y)*Coeff.rat 1 2,(v.z+w.z)*Coeff.rat 1 2⟩

theorem Site.mid_point (v w : Site) :
    (v.mid w).point=middle v.point w.point := by
  norm_num [mid,point,middle]
  exact ⟨by ring,by ring,by ring⟩

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Site.mid_point
#print axioms KuramotoCore.Round12.SmallArc.Site.masses_val
