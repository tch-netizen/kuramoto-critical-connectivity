import TangentFlow
import WeakTangentCost
import WeakTangentPhysicalFull

open scoped BigOperators
noncomputable section
namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

theorem absolute_third {M : ℝ} (hM : 0<M) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) (b : ℝ) (ht : ∀i∈B,|t i|≤b) (p : Fin 4) :
    |mom M B j t 3 p|≤b*mom M B j t 2 p := by
  unfold mom
  rw [← mul_av]
  apply abs_av_le hM
  intro i hi
  rw [show (t i)^3=t i*(t i)^2 by ring,abs_mul,abs_of_nonneg (sq_nonneg (t i))]
  exact mul_le_mul_of_nonneg_right (ht i (Finset.mem_filter.mp hi).1) (sq_nonneg _)

theorem cost_sum {X V : Fin 4→ℝ} {J E : ℝ}
    (hs : shift X≤1/10^30) (hE : 0≤E) (hm : (∑i,X i)=3+d)
    (hflow : ∀i,X i*(1+2*d-X i)/2≤J+6*E ∧ J≤X i*X (i+1)+4*E)
    (hV : ∀ i,0≤V i) :
    (∑i,cost X i*V i) ≤ (-(5/1000)*shift X+200*E)*(∑i,V i)-V 2 := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>
    mul_le_mul_of_nonneg_right (cost_bound X J E hs hE hm hflow i) (hV i))
  refine hh.trans (le_of_eq ?_)
  simp only [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,one_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,← Finset.mul_sum]

theorem complete_sum_bound (M : ℝ) (hM : 0<M) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (α : ℝ)
    (j : Fin n→Fin 4) (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (hn : (B.card:ℝ)=(3+d)*M)
    (hdeg : ∀i,1+2*d-externalMass M B≤av M B (fun v=>closedEdge G i v))
    (hs : shift (masses M B j)≤1/10^30) (b : ℝ) (hb : 0≤b)
    (ht : ∀i∈B,|t i|≤b) (hz : (∑i∈B,t i)=0) :
    let X := masses M B j
    let S := mom M B j t 1
    let V := mom M B j t 2
    let U := mom M B j t 3
    let E := total M B t 2+oppMass M G B j+externalMass M B
    (∑p,(a p*(X p*V p-S p^2)+edgeFull X S V U p))+
    (∑p,price X p*D X p*V p) ≤
    (-(5/1000)*shift X+200*E)*total M B t 2-V 2-3/2*(∑p,S p^2)+
      220*shift X*b*total M B t 2+1800*(total M B t 2)^2 := by
  have hcenter : (∑p,mom M B j t 1 p)=0 := by
    rw [mom_sum]
    simp only [total,av,pow_one,hz,zero_div]
  have hE := add_nonneg (add_nonneg (square_total_nonneg hM B t) (oppMass_nonneg hM G B j))
    (external_nonneg hM B)
  obtain ⟨F,hF⟩ := tangent_common_flow hM G h B α j m t hθ hdeg hs
  have hh := cost_sum hs hE (masses_sum hM B j hn) hF (square_mom_nonneg hM B j t)
  have hfull := local_complete_le (masses M B j) (mom M B j t 1) (mom M B j t 2)
    (mom M B j t 3) b hb hcenter (square_mom_nonneg hM B j t) (absolute_third hM B j t b ht)
  rw [Finset.sum_add_distrib,mom_sum] at hfull
  rw [mom_sum] at hh
  exact hfull.trans (add_le_add (add_le_add (sub_le_sub hh le_rfl) le_rfl) le_rfl)

theorem tangent_upper_scalar (Q H R R0 b h u V W O Y V2 S Z : ℝ)
    (hb : 0≤b) (hh : 0≤h) (hu : 0≤u) (hv : 0≤V) (hw : 0≤W) (ho : 0≤O)
    (hy : 0≤Y) (hv2 : 0≤V2) (hs : 0≤S) (hz : 0≤Z)
    (hQ : Q≤H+R-1/10*Z-2*O+(1440*h*b+520000*h^2)*V+645200*W)
    (hR : R≤R0-4*Y+12*u*V+24*b^2*O)
    (hH : H+R0≤(-(5/1000)*h+200*(V+O+u))*V-V2-3/2*S+220*h*b*V+1800*V^2) :
    Q≤ -5/1000*h*V-5/100*(O+S+V2+Y+Z)+10^7*((h*b+h^2)*V+V^2+W+u*V+O*V+b^2*O) := by
  linarith only [hQ,hR,hH,hw,ho,hy,hv2,hs,hz,sq_nonneg V,mul_nonneg hu hv,
    mul_nonneg ho hv,mul_nonneg (sq_nonneg b) ho,mul_nonneg (mul_nonneg hh hb) hv,
    mul_nonneg (sq_nonneg h) hv]

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.complete_sum_bound
