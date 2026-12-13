import WeakCycleError

open scoped BigOperators
namespace KuramotoCore.QuarterRepair
open Round12.TinyTrial QuarterKernel Round12.PhysicalDual Round12.WeakStray

theorem weak_repaired_means {n : ℕ} (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (ε : ℝ) (hε : 0≤ε) (hsmall : ε≤1/50) (hu : ∀ a,|u a|≤ε)
    (B R : Finset (Fin n)) (t : Phase n)
    (hj : ∀a∈B,u a=t a) (U : ℝ) (hU : (∑ a,|u a|)≤U)
    (hb : ((outside B).card : ℝ)≤ε*U)
    (hc : ε*((outside R).card : ℝ)≤33*ε*U)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+t a+(2*Real.pi)*(m a : ℝ))
    (V : (l : Fin 4) → retainedQuarterVertices R j l →
      retainedQuarterVertices R j (l+1) → ℝ)
    (hV : ∀ l a b,V l a b≤edge G a.val b.val)
    (hretain : ∀ l a b,(1-48000*ε)*edge G a.val b.val≤V l a b)
    (hbalance : ∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c) :
    ∀ l k,|repairedWeightedMean R j u V l-
      repairedWeightedMean R j u V k|≤
      960160*(2*ε)*(n : ℝ)*U := by
  let M := repairedWeightedMean R j u V
  let e := fun l => quarterCurvature G θ j l (l+1)+4*(n:ℝ)*((outside B).card:ℝ)-(M l-M (l+1))
  let E := 96016*(2*ε)*(n : ℝ)*U
  have herr : ∀ l,|e l|≤E := fun l =>
    masked_cycle_error G α j m u ε hε hsmall hu B R t hj U hU hb hc hθ V hV hretain hbalance l
  have he0 : M 0-M 1+e 0=quarterCurvature G θ j 0 1+4*(n:ℝ)*((outside B).card:ℝ) := by
    change M 0-M 1+(quarterCurvature G θ j 0 1+4*(n:ℝ)*((outside B).card:ℝ)-(M 0-M 1))=_
    ring
  have he1 : M 1-M 2+e 1=quarterCurvature G θ j 1 2+4*(n:ℝ)*((outside B).card:ℝ) := by
    change M 1-M 2+(quarterCurvature G θ j 1 2+4*(n:ℝ)*((outside B).card:ℝ)-(M 1-M 2))=_
    ring
  have he2 : M 2-M 3+e 2=quarterCurvature G θ j 2 3+4*(n:ℝ)*((outside B).card:ℝ) := by
    change M 2-M 3+(quarterCurvature G θ j 2 3+4*(n:ℝ)*((outside B).card:ℝ)-(M 2-M 3))=_
    ring
  have he3 : M 3-M 0+e 3=quarterCurvature G θ j 3 0+4*(n:ℝ)*((outside B).card:ℝ) := by
    change M 3-M 0+(quarterCurvature G θ j 3 0+4*(n:ℝ)*((outside B).card:ℝ)-(M 3-M 0))=_
    ring
  have hPS := weak_cycle_psd G h α B j m t hθ (fun a ha => by rw [← hj a ha]; exact (hu a).trans hsmall)
  have hmeans := approximate_weighted_means M e E herr (by
    intro v0 v1 v2 v3
    rw [he0,he1,he2,he3]
    exact hPS v0 v1 v2 v3)
  intro l k
  have hh := hmeans l k
  change |M l-M k|≤960160*(2*ε)*(n : ℝ)*U
  dsimp [E] at hh
  nlinarith only [hh]

theorem weak_profile_energy_lower {n : ℕ} (hn : 0<n) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (u : Phase n) (ε U : ℝ) (hε : 0<ε) (hsmall : ε≤1/1000000000)
    (hzero : (∑ a,u a)=0) (hU : 0≤U) (hnorm : U^2≤(n:ℝ)*variance Finset.univ u)
    (hbad : ((outside B).card : ℝ)≤3*ε*(n : ℝ))
    (hbadenergy : variance (outside B) u≤3*ε*variance Finset.univ u)
    (V : (l : Fin 4) → retainedQuarterVertices B j l →
      retainedQuarterVertices B j (l+1) → ℝ)
    (F : ℝ) (hF : (n : ℝ)^2/1024≤F)
    (hs : ∀ l,(∑ a,repairedDegree B j V l a)=F)
    (hdegree : ∀ l a,(n : ℝ)/64≤repairedDegree B j V l a)
    (hm : ∀l k, |repairedWeightedMean B j u V l-repairedWeightedMean B j u V k|≤960160*ε*(n:ℝ)*U) :
    (n : ℝ)*variance Finset.univ u/128≤
      repairedProfileEnergy B j u V F := by
  classical
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hc : ((outside B).card : ℝ)+(B.card : ℝ)=(n : ℝ) := by exact_mod_cast outside_card_add B
  have heps := mul_le_mul_of_nonneg_right hsmall hnR.le
  have hBpos : (0 : ℝ)<B.card := by nlinarith only [hbad,hc,heps,hnR]
  have hB : 0<B.card := by exact_mod_cast hBpos
  have hFp : 0<F := lt_of_lt_of_le (by positivity : (0 : ℝ)<(n : ℝ)^2/1024) hF
  have hE : 0≤960160*ε*(n : ℝ)*U := by positivity
  have hprof := retained_profile_energy_lower B hB j u V F ((n : ℝ)/64)
    (960160*ε*(n : ℝ)*U) hFp (by positivity) hE hs hdegree (fun l => hm l 0)
  have hv := retained_centered_energy_lower hn B u ε hε.le
    (by linarith only [hsmall]) hzero hbad hbadenergy
  have hvm := mul_le_mul_of_nonneg_left hv (show (0 : ℝ)≤(n : ℝ)/64 by positivity)
  apply finite_profile_error_absorption (n : ℝ) (variance Finset.univ u) U F ε
    (repairedProfileEnergy B j u V F) hnR
    (Finset.sum_nonneg (fun a _ => sq_nonneg (u a))) hnorm hε.le hsmall hF
  nlinarith only [hprof,hvm]


end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.weak_profile_energy_lower
