import WeakMainMask
import WeakStrayVariance

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray
open TinyTrial PhysicalDual QuarterRepair

theorem weak_same_to_clique {n : ℕ} (G : Graph n) (B R : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) (ε : ℝ)
    (hbad : ((outside R).card:ℝ)≤3*ε*(n:ℝ))
    (htrim : variance (outside R) (zeroExtension B t)≤3*ε*variance Finset.univ (zeroExtension B t)) :
    restrictedSameEnergy G B j t≤retainedCliqueEnergy R j (zeroExtension B t)+
      12*ε*(n:ℝ)*variance Finset.univ (zeroExtension B t) := by
  let u := zeroExtension B t
  let W := fun i k => if j i=j k then (1:ℝ) else 0
  have hw (i k : Fin n) : 0≤W i k := by dsimp [W]; split_ifs <;> norm_num
  have hw1 (i k : Fin n) : W i k≤1 := by dsimp [W]; split_ifs <;> norm_num
  have hsym (i k : Fin n) : W i k=W k i := by simp only [W,eq_comm]
  have hs : restrictedSameEnergy G B j t≤(1/2:ℝ)*∑i,∑k,W i k*(u i-u k)^2 := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤1/2)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      (fun i _ _=>Finset.sum_nonneg (fun k _=>mul_nonneg (hw i k) (sq_nonneg _))))
    apply Finset.sum_le_sum
    intro i hi
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      (fun k _ _=>mul_nonneg (hw i k) (sq_nonneg _)))
    apply Finset.sum_le_sum
    intro k hk
    simp only [W,u,zeroExtension,hi,hk,ite_true]
    split_ifs
    · exact mul_le_mul_of_nonneg_right (Projective.closedEdge_le_one G i k) (sq_nonneg _)
    · simp
  have hclique : (1/2:ℝ)*(∑ i∈R,∑ k∈R,W i k*(u i-u k)^2)=retainedCliqueEnergy R j u := by
    unfold retainedCliqueEnergy
    rw [same_retained_pair_sum R j (fun i k => (u i-u k)^2)]
    simp only [W,ite_mul,one_mul,zero_mul]
  have hh := symmetric_trim_dirichlet_bound R u W hw hw1 hsym
  rw [hclique] at hh
  have hV : 0≤variance Finset.univ u := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have he := mul_le_mul_of_nonneg_left htrim (show 0≤2*(n:ℝ) by positivity)
  have hb := mul_le_mul_of_nonneg_right hbad (mul_nonneg (by norm_num : (0:ℝ)≤2) hV)
  nlinarith only [hh,hs,he,hb]

/-- Both quarter trials on the full main set have a common bound in terms
of the retained clique energy and an error small in the main norm. -/
theorem weak_mass_soft {n : ℕ} (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    (B R : Finset (Fin n)) (_hRB : R⊆B) (α : ℝ) (j : Fin n→Fin 4)
    (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (ε : ℝ) (hε : 0≤ε) (hsmall : ε≤1/50) (ht : ∀i∈B,|t i|≤ε)
    (hbad : ((outside R).card:ℝ)≤3*ε*(n:ℝ))
    (htrim : variance (outside R) (zeroExtension B t)≤3*ε*variance Finset.univ (zeroExtension B t))
    (hbudget : ((outside B).card:ℝ)*(∑i∈B,|t i|)≤ε*(n:ℝ)*variance Finset.univ (zeroExtension B t))
    (f : Fin 4→ℝ) (hf : f=QuarterSupport.quarterCos ∨ f=QuarterSupport.quarterSin) :
    restrictedQuadratic G θ B (fun i=>f (j i))≤retainedCliqueEnergy R j (zeroExtension B t)+
      20*ε*(n:ℝ)*variance Finset.univ (zeroExtension B t) := by
  have hmain := localMinimum_restricted_soft_upper G h B α j m t (fun i _=>hθ i)
    ε hε (by linarith only [hsmall]) ht f hf
  have hs := weak_same_to_clique G B R j t ε hbad htrim
  have hp := mul_le_mul_of_nonneg_left (restricted_pair_energy_bound B t) hε
  rw [masked_univ_variance] at hs hbudget ⊢
  have hV : 0≤variance B t := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hpos : 0≤ε*(n:ℝ)*variance B t := by positivity
  nlinarith only [hmain,hs,hp,hbudget,hpos]

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.weak_mass_soft
