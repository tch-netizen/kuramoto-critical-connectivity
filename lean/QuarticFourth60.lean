import QuarticGramReduced60
import QuarticSufficiency60

namespace KuramotoCore.Round12.Quartic

open R60

/-- A global fourth harmonic lower bound for arbitrary finite graphs.
    Phases can repeat and need not respect any rotational symmetry. -/
theorem closed_fourth_lower {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (hdeg : (6929/10000:ℝ)*(n:ℝ)≤(minimumDegree G:ℝ)+1) :
    (3/5:ℝ)*(n:ℝ)<Real.sqrt (orderNormSq (fun x=>4*θ x)) :=
  fourth_lower_of_residue gramBundle_bound hn G h hns hdeg

theorem connectivity_fourth_lower {n : ℕ} (hn : 2≤n) (G : Graph n)
    (hG : (6929/10000:ℝ)≤connectivity G) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ) :
    (3/5:ℝ)*(n:ℝ)<Real.sqrt (orderNormSq (fun x=>4*θ x)) := by
  have hden : (0:ℝ)<((n-1:ℕ):ℝ) := by exact_mod_cast (show 0<n-1 by omega)
  have hm := (le_div_iff₀ hden).mp hG
  simp only [connectivity,Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at hm
  exact closed_fourth_lower (by omega) G h hns (by linarith only [hm])

end KuramotoCore.Round12.Quartic

#print axioms KuramotoCore.Round12.Quartic.closed_fourth_lower
#print axioms KuramotoCore.Round12.Quartic.connectivity_fourth_lower
