import SmallModelSites

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open SmallSign SectorTrial

def topSite (a : Coeff) : Site := ⟨0,a,-a⟩
def bottomSite (a : Coeff) : Site := ⟨a,0,-a⟩
def farSite : Site := ⟨0,0,-siteDepth⟩
def spikeSite : Site := ⟨siteShort,0,siteShort⟩
def baseSite : Site := ⟨0,0,0⟩
def sameSite : Site := ⟨siteLong*Coeff.rat 1 2,siteLong*Coeff.rat 1 2,0⟩
def starSite := bottomSite siteRho

def sites : Fin 11 → Site :=
  ![topSite siteSide,farSite,starSite,baseSite,bottomSite siteSide,
    topSite siteShort,sameSite.mid starSite,sameSite,bottomSite siteLong,
    spikeSite,spikeSite.mid starSite]

def trueSites : Fin 11 → Point :=
  ![high side,pole,star,B,low side,high short,midS,equal,low long,peak,topS]

theorem true_sites (a : Fin 11) : (sites a).point=trueSites a := by
  have ht (v : Coeff) : (topSite v).point=high v.val := by
    norm_num [topSite,Site.point,high]
  have hb (v : Coeff) : (bottomSite v).point=low v.val := by
    norm_num [bottomSite,Site.point,low]
  have hf : farSite.point=pole := by norm_num [farSite,Site.point,pole,siteDepth_val]
  have hs : spikeSite.point=peak := by norm_num [spikeSite,Site.point,peak,siteShort_val]
  have he : sameSite.point=equal := by
    norm_num [sameSite,Site.point,equal,siteLong_val]
    ring
  have hz : baseSite.point=B := by norm_num [baseSite,Site.point,B]
  have hm : starSite.point=star := by rw [starSite,hb,siteRho_val]; rfl
  fin_cases a <;> norm_num [sites,trueSites,Site.mid_point,ht,hb,hf,hs,he,hz,hm,
    siteShort_val,siteLong_val,siteSide_val,midS,topS]

def siteId : Fin 12 → Fin 4 → Fin 11 :=
  ![![0,1,2,3],![0,1,2,4],![5,6,2,3],![5,7,6,3],
    ![5,6,2,8],![5,7,6,8],![9,7,6,3],![9,7,6,8],
    ![10,6,2,3],![10,6,2,8],![9,6,10,3],![9,6,10,8]]

theorem site_node (i : Fin 12) (j : Fin 4) :
    trueSites (siteId i j)=nodes i j := by
  fin_cases i <;> fin_cases j <;> rfl

def boxCorners (i : Fin 12) (j : Fin 4) : Fin 4 → Coeff :=
  (sites (siteId i j)).masses

theorem boxCorners_val (i : Fin 12) (j k : Fin 4) :
    (boxCorners i j k).val=corners i j k := by
  rw [boxCorners,Site.masses_val,true_sites,site_node]
  rfl

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.true_sites
#print axioms KuramotoCore.Round12.SmallArc.site_node
#print axioms KuramotoCore.Round12.SmallArc.boxCorners_val
