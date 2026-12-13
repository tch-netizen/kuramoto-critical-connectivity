import FourthMomentConcentration
import MomentRigidity
import QuarterSupport

namespace KuramotoCore

/-- Including the endpoint: at most n/4 missing nonself neighbors already suffices.
The cubic condition excludes the four-phase equality case left by the Hessian. -/
theorem localMinimum_synchronous_missing_quarter {n : ℕ} (hn : 0 < n)
    (G : Graph n) (hG : G.Preconnected) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hmiss : ∀ i, missingCount G i ≤ (n:ℝ)/4) :
    Synchronous θ := by
  by_contra hns
  have hz := localMinimum_first_moment_zero hn G hG h hns hmiss
  have hf := localMinimum_fourth_moment_missing_bound G h ((n:ℝ)/4) hmiss
  have h2 := orderNormSq_nonneg (fun i => 2*θ i)
  have h3 := orderNormSq_nonneg (fun i => 3*θ i)
  have h4le := orderNormSq_le_card_sq (fun i => 4*θ i)
  have h4 : orderNormSq (fun i => 4*θ i) = (n:ℝ)^2 := by
    rw [hz] at hf
    nlinarith
  exact hns (QuarterSupport.synchronous_of_fourfold_synchronous G hG h
    ((orderNormSq_eq_card_sq_iff _).mp h4))

/-- A finite-size improvement over connectivity 3/4: the closed degree is at least3n/4. -/
theorem localMinimum_synchronous_closed_degree {n : ℕ} (hn : 0 < n)
    (G : Graph n) (hdeg : (3/4:ℝ)*(n:ℝ) ≤ (minimumDegree G:ℝ)+1)
    {θ : Phase n} (h : IsLocalMinimum G θ) : Synchronous θ := by
  classical
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hpre : G.Preconnected := by
    apply preconnected_of_minDegree G
    have hd : (n:ℝ) < 2*((minimumDegree G:ℝ)+1) := by linarith
    change n < 2*(minimumDegree G+1)
    exact_mod_cast hd
  apply localMinimum_synchronous_missing_quarter hn G hpre h
  intro i
  have hm : minimumDegree G ≤ G.degree i := G.minDegree_le_degree i
  have hmR : (minimumDegree G:ℝ) ≤ (G.degree i:ℝ) := by exact_mod_cast hm
  have he := degree_add_missingCount G i
  linarith

theorem localMinimum_synchronous_finite_connectivity {n : ℕ} (hn : 2 ≤ n)
    (G : Graph n)
    (hG : ((3/4:ℝ)*(n:ℝ)-1)/((n:ℝ)-1) ≤ connectivity G)
    {θ : Phase n} (h : IsLocalMinimum G θ) : Synchronous θ := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hden : (0:ℝ) < (n:ℝ)-1 := by linarith
  have hcast : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have hh : ((3/4:ℝ)*(n:ℝ)-1)/((n:ℝ)-1) ≤
      (minimumDegree G:ℝ)/((n:ℝ)-1) := by
    simpa only [connectivity,hcast] using hG
  have hd := (div_le_div_iff_of_pos_right hden).mp hh
  apply localMinimum_synchronous_closed_degree (by omega) G _ h
  linarith

/-- The earlier .749 target is completely formalized here for sizes at most251.
This statement does not assert the all-size .749 theorem. -/
theorem localMinimum_synchronous_0749_small {n : ℕ} (hn : 2 ≤ n) (hsize : n ≤ 251)
    (G : Graph n) (hG : (749/1000:ℝ) ≤ connectivity G)
    {θ : Phase n} (h : IsLocalMinimum G θ) : Synchronous θ := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hsR : (n:ℝ) ≤ 251 := by exact_mod_cast hsize
  have hden : (0:ℝ) < ((n-1:ℕ):ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have hcast : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have hd : (749/1000:ℝ)*((n:ℝ)-1) ≤ (minimumDegree G:ℝ) := by
    have hh := (le_div_iff₀ hden).mp hG
    simpa only [connectivity,hcast] using hh
  apply localMinimum_synchronous_closed_degree (by omega) G _ h
  linarith

#print axioms localMinimum_synchronous_missing_quarter
#print axioms localMinimum_synchronous_closed_degree
#print axioms localMinimum_synchronous_finite_connectivity
#print axioms localMinimum_synchronous_0749_small

end KuramotoCore
