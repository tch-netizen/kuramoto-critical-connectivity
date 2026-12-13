import QuarterMomentNormalization
import QuarterMatrixDual

open scoped BigOperators
namespace KuramotoCore.QuarterKernel

theorem weighted_root_response_normalization (D : Fin 5→Fin 5→ℝ) (S T v : Fin 4→ℝ) (N E : ℝ)
    (hN : 0<N) (hE : 0<E) :
    responsePair D (fun i => S i/N) (fun i => N*T i/E) (fun i => v i/E) 1=
      responsePair D S T v E/E := by
  unfold responsePair
  rw [add_div,Finset.sum_div,mul_div_cancel_right₀ _ (ne_of_gt hE),mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc (D i.succ i.succ),normalized_profile_product _ _ _ _ (ne_of_gt hN)]
  ring

theorem weighted_root_pair_of_raw (YC YS : Fin 5→Fin 5→ℝ) (S T Z C : Fin 4→ℝ) (N E ε : ℝ)
    (hN : 0<N) (hE : 0<E)
    (hresponse : -ε*E≤responsePair YC S T (cosineMoment Z C) E+
      responsePair YS S T (sineMoment Z C) E) :
    -ε≤responsePair YC (fun i => S i/N) (fun i => N*T i/E)
      (cosineMoment (fun i => Z i/E) (fun i => C i/E)) 1+
    responsePair YS (fun i => S i/N) (fun i => N*T i/E)
      (sineMoment (fun i => Z i/E) (fun i => C i/E)) 1 := by
  rw [funext (cosineMoment_div Z C E),funext (sineMoment_div Z C E)]
  rw [weighted_root_response_normalization YC S T _ N E hN hE,
      weighted_root_response_normalization YS S T _ N E hN hE,← add_div]
  exact (le_div_iff₀ hE).mpr hresponse

end KuramotoCore.QuarterKernel
#print axioms KuramotoCore.QuarterKernel.weighted_root_response_normalization
#print axioms KuramotoCore.QuarterKernel.weighted_root_pair_of_raw
