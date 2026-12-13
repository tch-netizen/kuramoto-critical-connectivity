import TangentGroupBounds

open scoped BigOperators
noncomputable section
namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

theorem sum_succ_pair (f : Fin 4→ℝ) : (∑p,(f p+f (p+1)))=2*(∑p,f p) := by
  rw [Finset.sum_add_distrib]
  have ha := Equiv.sum_comp (Equiv.addRight (1:Fin 4)) f
  simp only [Equiv.coe_addRight] at ha
  rw [ha,two_mul]

theorem tangent_assembly (M : ℝ) (hM : 0<M) (G : Graph n) (θ : Phase n) (B : Finset (Fin n)) (α : ℝ)
    (j : Fin n→Fin 4) (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (hs : shift (masses M B j)≤1/10^30) (b : ℝ) (hb : 0≤b) (hb1 : b≤1/10^30)
    (ht : ∀i∈B,|t i|≤b) :
    let X := masses M B j
    let S := mom M B j t 1
    let V := mom M B j t 2
    let U := mom M B j t 3
    tangentValue M G θ B j t≤
      (∑p,(a p*(X p*V p-S p^2)+edgeFull X S V U p))+
      (∑p,incidencePrice M G B j t p)-1/10*(∑p,debtPair M G B j t p)-
      2*oppMass M G B j+
      (1440*shift X*b+520000*(shift X)^2)*total M B t 2+645200*total M B t 4 := by
  let X := masses M B j
  let S := mom M B j t 1
  let V := mom M B j t 2
  let U := mom M B j t 3
  let W := mom M B j t 4
  let F := pairValue G θ X j t
  have hloc (p : Fin 4) :
      pairAv M B j p p F/2+pairAv M B j p (p+1) F+pairAv M B j p (p+2) F/2≤
      (a p*(X p*V p-S p^2)+edgeFull X S V U p)+incidencePrice M G B j t p-
        1/10*debtPair M G B j t p-av M (group B j p) (oppRow M G B j)+
        1440*shift X*b*V p+260000*(shift X)^2*(V p+V (p+1))+
        1200*W p+322000*(W p+W (p+1)) := by
    have hi := tangent_internal M hM G θ B α j m t hθ hs b hb hb1 ht p
    have ha := tangent_next M hM G θ B α j m t hθ hs b hb hb1 ht p
    have ho := tangent_opposite M hM G θ B α j m t hθ hs b hb hb1 ht p
    dsimp only [F,X,S,V,U,W] at hi ha ho ⊢
    linarith only [hi,ha,ho]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun p _=>hloc p)
  rw [tangentValue_eq]
  refine hh.trans ?_
  have hs2 : (∑p,V p)=total M B t 2 := mom_sum M B j t 2
  have hs4 : (∑p,W p)=total M B t 4 := mom_sum M B j t 4
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,av_groups]
  have hf (f : Fin 4→ℝ) : (∑p,f (p+1))=∑p,f p :=
    Equiv.sum_comp (Equiv.addRight (1:Fin 4)) f
  rw [hf V,hf W,hs2,hs4]
  dsimp only [oppMass,X,V,S,U]
  exact le_of_eq (by ring)

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.tangent_assembly
