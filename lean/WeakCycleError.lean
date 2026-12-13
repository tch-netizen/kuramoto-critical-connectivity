import WeakMainMask
import MixedStrayCycle

open scoped BigOperators
namespace KuramotoCore.QuarterRepair
open Round12.TinyTrial QuarterKernel Round12.PhysicalDual Round12.WeakStray

theorem masked_cycle_error {n : ℕ} (G : Graph n) {θ : Phase n}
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
    (hbalance : ∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c) (l : Fin 4) :
    |quarterCurvature G θ j l (l+1)+4*(n : ℝ)*((outside B).card : ℝ)-
      (repairedWeightedMean R j u V l-
        repairedWeightedMean R j u V (l+1))|≤
      96016*(2*ε)*(n : ℝ)*U := by
  classical
  let f := fun a b => if j a=l ∧ j b=l+1 then edge G a b*Real.sin (u a-u b) else 0
  have hf : ∀ a b,|f a b|≤2*ε := by
    intro a b
    dsimp [f]
    split_ifs
    · by_cases had : G.Adj a b
      · simp only [edge,had,if_true,one_mul]
        exact (Real.abs_sin_le_abs (x:=u a-u b)).trans ((abs_sub (u a) (u b)).trans
          (by linarith only [hu a,hu b]))
      · simp only [edge,had,if_false,zero_mul,abs_zero]
        positivity
    · simp only [abs_zero]
      positivity
  let g := fun a b => if j a=l ∧ j b=l+1 then edge G a b*Real.sin (t a-t b) else 0
  have hg (a b : Fin n) : |g a b|≤1 := by
    dsimp [g]
    split_ifs
    · rw [abs_mul,abs_of_nonneg (edge_nonneg G a b)]
      exact (mul_le_mul (edge_le_one G a b) (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    · norm_num
  have ht := restricted_pair_error B g 1 (by norm_num) hg
  have ht' := restricted_pair_error B f 1 (by norm_num) (fun a b => (hf a b).trans (by linarith only [hsmall]))
  have htR := restricted_pair_error R f (2*ε) (by positivity) hf
  have hsub : (∑ a∈B,∑ b∈B,g a b)=(∑ a∈B,∑ b∈B,f a b) := by
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb'
    dsimp [g,f]
    rw [hj a ha,hj b hb']
  have hfull : (∑ a,∑ b,g a b)=quarterCurvature G θ j l (l+1) := by
    rw [forward_curvature_eq_sine G θ α j m t hθ,quarterSineBlock_filtered]
  have hmain : (∑ a ∈ R,∑ b ∈ R,f a b)=quarterSineBlock G R j u l :=
    (quarterSineBlock_filtered G R j u l).symm
  rw [hsub,hfull] at ht
  rw [hmain] at htR
  have herr := repaired_sine_block_error
    (fun (a : retainedQuarterVertices R j l) (b : retainedQuarterVertices R j (l+1)) => edge G a.val b.val)
    (V l) (fun a => u a.val) (fun b => u b.val) ε 48000
    (fun a b => edge_nonneg G a.val b.val) (fun a b => edge_le_one G a.val b.val)
    (hV l) (hretain l) hε (by linarith only [hsmall]) (by norm_num)
    (fun a => hu a.val) (fun b => hu b.val)
  rw [← quarterSineBlock_typed,repaired_mean_difference R j u V hbalance l] at herr
  have hcard (k : Fin 4) : (Fintype.card (retainedQuarterVertices R j k) : ℝ)≤n := by
    rw [show Fintype.card (retainedQuarterVertices R j k)=(group R j k).card from Fintype.card_coe _]
    exact_mod_cast (show (group R j k).card≤n by simpa using Finset.card_le_univ (group R j k))
  have hU0 : 0≤∑ a,|u a| := Finset.sum_nonneg (fun a _ => abs_nonneg _)
  have hprod (k r : Fin 4) :
      (Fintype.card (retainedQuarterVertices R j k) : ℝ)*
        (∑ a : retainedQuarterVertices R j r,|u a.val|)≤(n : ℝ)*(∑ a,|u a|) :=
    mul_le_mul (hcard k) (retained_abs_sum_le R j u r)
      (Finset.sum_nonneg (fun a _ => abs_nonneg _)) (Nat.cast_nonneg n)
  have hsum := add_le_add (hprod (l+1) l) (hprod l (l+1))
  have hm := mul_le_mul_of_nonneg_left hsum (show 0≤(48000+2)*ε by positivity)
  have hw := mul_le_mul_of_nonneg_left hU0 (show 0≤ε*(n:ℝ) by positivity)
  have hscale := mul_le_mul_of_nonneg_left hU (show 0≤ε*(n:ℝ) by positivity)
  have hnb := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n : (0:ℝ)≤n)
  have hnc := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n : (0:ℝ)≤n)
  have hb0 : 0≤(n:ℝ)*((outside B).card:ℝ) := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp ht').1,
    (abs_le.mp ht').2,(abs_le.mp htR).1,(abs_le.mp htR).2,(abs_le.mp herr).1,
    (abs_le.mp herr).2,hm,hw,hscale,hnb,hnc,hb0]

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.masked_cycle_error
