import WeakCycleMeans
import WeakMaskTransfer
import QuarterCliqueProfile

open scoped BigOperators
namespace KuramotoCore.QuarterRepair
open Round12.TinyTrial QuarterKernel Round12.PhysicalDual Round12.WeakStray


theorem weak_masked_energy {n : ℕ} (hn : 0<n) (G : Graph n)
    {θ : Phase n} (h : IsLocalMinimum G θ)
    (B R : Finset (Fin n)) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (t : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : 2*ε≤1/1000000000)
    (u : Phase n) (hu : ∀a,|u a|≤ε) (hj : ∀a∈B,u a=t a)
    (hz : (∑ i,u i)=0) (U : ℝ) (hU : 0≤U) (hUsq : U^2=(n:ℝ)*variance Finset.univ u)
    (hb : ((outside B).card : ℝ)≤ε*U)
    (hc : ε*((outside R).card : ℝ)≤33*ε*U)
    (hbad : ((outside R).card:ℝ)≤3*ε*(n:ℝ))
    (htrim : variance (outside R) u≤3*ε*variance Finset.univ u)
    (hsize : ∀ l,(n:ℝ)/16≤((group R j l).card:ℝ))
    (F : ℝ) (V : (l : Fin 4) → retainedQuarterVertices R j l → retainedQuarterVertices R j (l+1) → ℝ)
    (hF : (n : ℝ)^2/1024≤F)
    (hV : ∀ l a b,0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
      (1-48000*ε)*edge G a.val b.val≤V l a b)
    (hflow : ∀ l,(∑ a,repairedDegree R j V l a)=F)
    (hbal : ∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c)
    (hdeg : ∀ l a,(n : ℝ)/64≤repairedDegree R j V l a ∧ repairedDegree R j V l a≤n) :
    (∀l k,|repairedWeightedMean R j u V l-repairedWeightedMean R j u V k|≤
      960160*(2*ε)*(n : ℝ)*U) ∧
    (n : ℝ)*variance Finset.univ u≤2048*retainedCliqueEnergy R j u := by
  have hL : (∑i,|u i|)≤U := by
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun _ _=>abs_nonneg _)) hU).mp
    rw [hUsq]
    exact abs_sum_sq_le_variance Finset.univ u
  have hm := weak_repaired_means G h α j m u ε hε.le (by linarith only [hsmall]) hu B R t hj
    U hL hb hc hθ V (fun l a b=>(hV l a b).2.1) (fun l a b=>(hV l a b).2.2) hbal
  have ha := weak_profile_energy_lower hn R j u (2*ε) U (by positivity) hsmall hz hU hUsq.le
    (by linarith only [hbad,Nat.cast_nonneg (α:=ℝ) (outside R).card])
    (by linarith only [htrim,show 0≤variance (outside R) u from Finset.sum_nonneg (fun _ _=>sq_nonneg _)])
    V F hF hflow (fun l a=>(hdeg l a).1) hm
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hFp : 0<F := lt_of_lt_of_le (by positivity : (0:ℝ)<(n:ℝ)^2/1024) hF
  have hd := repaired_profile_le_clique hn R j u V F hFp hflow (fun l a=>(hdeg l a).2) hsize
  exact ⟨hm,by linarith only [ha,hd]⟩

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.weak_masked_energy
