import WeakShiftCapacity
import WeakMassLoss
import MixedStrayProfile

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray
open TinyTrial PhysicalDual QuarterRepair QuarterKernel RootStrayCompatibility

/-- Shifted common-flow comparison for an actual minimum at the endpoint. -/
theorem shifted_mass_witness {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (B : Finset (Fin n)) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (t : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/10000000000000000000000)
    (ht : ∀ i∈B,|t i|≤ε/4) (hβ : ((outside B).card:ℝ)≤ε^2*(n:ℝ)/100)
    (hdegree : ∀ i,S7Explicit.mu0*(n : ℝ)≤(G.degree i : ℝ)+1)
    (htorque : ((∑ i∈B,|t i|)+((outside B).card:ℝ))/(n:ℝ)≤
      (1/800000)*(weakFar ε)^3/10000000)
    (hfar : ∀ e∈outside B,weakFar ε≤Real.cos (θ e-α)^2 ∧ weakFar ε≤Real.sin (θ e-α)^2)
    (hmax : ∀ l,(group (weakRetained G B j ε) j l).card≤(group (weakRetained G B j ε) j 0).card)
    (h13 : (group (weakRetained G B j ε) j 3).card≤(group (weakRetained G B j ε) j 1).card) :
    let C := weakRetained G B j ε
    let u := zeroExtension B t
    let U := Real.sqrt ((n:ℝ)*variance Finset.univ u)
    ((outside C).card:ℝ)≤3*ε*(n:ℝ) ∧
    (∀ l,(n:ℝ)/16≤((group C j l).card:ℝ)) ∧
    ∃ (F : ℝ) (V : (l : Fin 4) → retainedQuarterVertices C j l → retainedQuarterVertices C j (l+1) → ℝ),
      (n : ℝ)^2/1024≤F ∧
      (∀ l a b,0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
        (1-48000*ε)*edge G a.val b.val≤V l a b) ∧
      (∀ l,(∑ a,repairedDegree C j V l a)=F) ∧
      (∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c) ∧
      (∀ l a,(n : ℝ)/64≤repairedDegree C j V l a ∧ repairedDegree C j V l a≤n) ∧
      (∀ l a,(S7Explicit.mu0-48004*ε)*(C.card : ℝ)-((group C j l).card : ℝ)≤2*repairedDegree C j V l a) ∧
      ∃ (s : Fin 3) (r : Fin 4→ℝ), (∀i,0≤r i) ∧ (∑i,r i)=1 ∧
        mass s r=weakShift (fun l=>((group C j l).card:ℝ)/(C.card:ℝ)) (48004*ε) ∧
        (1/4≤cosWeight s r ∧ cosWeight s r≤1) ∧ (1/4≤sinWeight s r ∧ sinWeight s r≤1) ∧
        (1/800000)*(weakFar ε)^2*((outside B).card:ℝ)≤16384*variance B t ∧
        oppositeCount G B j≤16*(n:ℝ)*variance B t ∧
        ε*((B \ C).card:ℝ)≤32*variance B t ∧
        ((outside B).card:ℝ)≤ε*U ∧ ε*((outside C).card:ℝ)≤33*ε*U ∧
        variance (outside C) u≤3*ε*variance Finset.univ u ∧
        ((outside B).card:ℝ)*(∑ i∈B,|t i|)≤ε*(n:ℝ)*variance Finset.univ u ∧
        ∀ (f g : Fin 4→ℝ), (∀l,|f l|≤4) → (∀l,|g l|≤4) →
          0≤cosWeight s r*restrictedQuadratic G θ B
              (fun i=>QuarterSupport.quarterCos (j i)+quarterProfileTest C j t f i)+
            sinWeight s r*restrictedQuadratic G θ B
              (fun i=>QuarterSupport.quarterSin (j i)+quarterProfileTest C j t g i) := by
  let C := weakRetained G B j ε
  let X := fun l => ((group C j l).card:ℝ)/(C.card:ℝ)
  let Δ := 48004*ε
  let Y := weakShift X Δ
  let γ := 200*Δ+3*ε
  let E := Y 0+γ
  let O := Y 1+γ
  let ν := S7Explicit.mu0-γ
  have hCB : C⊆B := weakRetained_subset G B j ε
  have hμ0 : 6929/10000≤S7Explicit.mu0 := by linarith only [S7Explicit.mu0_bounds.1]
  have hε1 : ε≤1 := by linarith only [hsmall]
  have hη : (0:ℝ)<1/800000 := by norm_num
  have hη1 : (1/800000:ℝ)≤1 := by norm_num
  have hs := weakFar_pos hε
  have hs1 := weakFar_le_one hε hε1
  obtain ⟨hbad,hsize,F,V,hF,hV,hflow,hbal,hdeg,hfloor⟩ :=
    weak_mass_repair hn G h hns B α j m t hθ S7Explicit.mu0 ε hμ0 hε (by linarith only [hsmall]) ht hβ hdegree
  obtain ⟨s,r,hr,hrs,hrep,hE,hO,hd,h0,h2,h1,h3,hν,hdegree',ha,hb,hfirst,hsecond⟩ :=
    weakShift_mass_capacity hn G B C j ε hε hsmall hdegree hCB hbad hsize hmax h13 F V
      (fun l a b => (hV l a b).2.1) hflow hfloor
  have hraw :
      (1/800000)*(weakFar ε)^2*((outside B).card:ℝ)≤16384*variance B t ∧
      oppositeCount G B j≤16*(n:ℝ)*variance B t ∧
      ε*((B \ C).card:ℝ)≤32*variance B t ∧ variance (B \ C) t≤2*ε*variance B t := by
    by_cases hB : (outside B).Nonempty
    · exact weak_mass_paid_trim hn G h α B hB j m t hθ ν E O (cosWeight s r) (sinWeight s r)
        (1/800000) (weakFar ε) hE hO hd h0 h2 h1 h3 hν hdegree' ha hb hη hη1 hs hs1
        htorque hfirst hsecond hfar ε hε hε1 ht hβ
    · have hc : (outside B).card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hB)
      have hh := weak_opposite_coarse G h B α j m t hθ
        (fun i hi=>(ht i hi).trans (by linarith only [hε1]))
      simp only [hc,Nat.cast_zero,mul_zero,zero_mul,add_zero] at hh
      refine ⟨?_,hh,weak_mass_variance_loss hn G B j t ε hε hε1 ht hβ hh⟩
      rw [hc,Nat.cast_zero,mul_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  obtain ⟨hpaid,hop,hcount,htrim⟩ := hraw
  obtain ⟨hβU,hCU,htrimMasked,hbudget⟩ :=
    weak_masked_loss B C t ε hε hε1 hCB ht htorque hpaid hcount htrim
  refine ⟨hbad,hsize,F,V,hF,hV,hflow,hbal,hdeg,hfloor,s,r,hr,hrs,hrep,ha,hb,hpaid,hop,hcount,
    hβU,hCU,htrimMasked,hbudget,?_⟩
  intro f g hf hg
  have hmix := localMinimum_mixed_profile_strays hn G h α B j m t hθ ν E O
    (cosWeight s r) (sinWeight s r) (1/800000) (weakFar ε)
    hE hO hd h0 h2 h1 h3 hν hdegree' ha hb hη hη1 hs hs1 htorque hfirst hsecond hfar
    C hCB f g hf hg (fun i hi=>(ht i hi).trans (by linarith only [hsmall]))
  exact le_trans (by positivity) hmix

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.shifted_mass_witness
