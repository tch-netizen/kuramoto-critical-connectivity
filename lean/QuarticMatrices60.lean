import QuarticBounds60
import QuarticGramData60

namespace KuramotoCore.Round12.Quartic.R60

theorem matrices_nonneg {n : ℕ} (hn : 0<n) (G : Graph n) [DecidableRel G.Adj] {θ : Phase n}
    (hm : IsLocalMinimum G θ) (hd : ∀i,(6929/10000:ℝ)*(n:ℝ)≤(G.degree i:ℝ)+1)
    (hb : Box θ) : 0≤eval (rawEval G θ) gramBundle :=
  bundle_nonneg (rawEval G θ)
    (degree_gram hn G θ hd true columns00)
    (degree_gram hn G θ hd false columns01)
    (loc_gram hn G θ true true 1 132250000000000 (box_local θ hb 1) columns02)
    (loc_gram hn G θ true false 1 132250000000000 (box_local θ hb 1) columns03)
    (loc_gram hn G θ true true 2 521665600000000 (box_local θ hb 2) columns04)
    (loc_gram hn G θ true false 2 521665600000000 (box_local θ hb 2) columns05)
    (loc_gram hn G θ true true 4 3600000000000000 (box_local θ hb 4) columns06)
    (loc_gram hn G θ true false 4 3600000000000000 (box_local θ hb 4) columns07)
    (pair_gram G θ true true true columns08)
    (pair_gram G θ false true true columns09)
    (pair_gram G θ true true false columns10)
    (pair_gram G θ false true false columns11)
    (pair_gram G θ true false true columns12)
    (pair_gram G θ false false true columns13)
    (pair_gram G θ true false false columns14)
    (pair_gram G θ false false false columns15)
    (hessian_gram G hm 0 columns16)
    (hessian_gram G hm 1 columns17)
    (product_gram G θ 1 columns18)
    (hessian_gram G hm 2 columns19)
    (product_gram G θ 2 columns20)
    (hessian_gram G hm 3 columns21)
    (product_gram G θ 3 columns22)
    (hessian_gram G hm 4 columns23)
    (product_gram G θ 4 columns24)
    (hessian_gram G hm 5 columns25)
    (product_gram G θ 5 columns26)
    (hessian_gram G hm 6 columns27)
    (product_gram G θ 6 columns28)
    (hessian_gram G hm 7 columns29)
    (product_gram G θ 7 columns30)
    (hessian_gram G hm 8 columns31)
    (product_gram G θ 8 columns32)
    (hessian_gram G hm 9 columns33)
    (product_gram G θ 9 columns34)
    (product_gram G θ 0 columns35)

end KuramotoCore.Round12.Quartic.R60

#print axioms KuramotoCore.Round12.Quartic.R60.matrices_nonneg
