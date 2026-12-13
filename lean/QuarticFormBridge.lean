import QuarticDegree
import QuarticLaplace
import QuarticPower
import QuarticGram
import QuarticForms

open scoped BigOperators
noncomputable section
namespace KuramotoCore.Round12.Quartic
open Projective

variable {n : ℕ}

def rawEval (G : Graph n) (θ : Phase n) : Raw → ℝ := value G θ ∘ norm

theorem rawEval_moment (G : Graph n) (θ : Phase n) (e : Bool) (i j f : ℤ) :
    rawEval G θ (e,i,j,f)=moment G θ e i j f := rfl

theorem gram_positive {α : Type} (G : Graph n) (θ : Phase n)
    (f : α → α → ℤ → Form) (l : List (α × List ℤ)) {K : α → α → ℝ}
    (hp : Positive K)
    (hf : ∀i j z,eval (rawEval G θ) (f i j z)=(z:ℝ)*K i j) :
    0≤eval (rawEval G θ) (gram f l) := by
  apply eval_gram_nonneg _ _ _ K hf hp.symm
  intro w
  rw [← bil_formula]
  exact hp.pos w

theorem scale_pos : 0<(scale:ℝ) := by norm_num [scale]

theorem density_eq : (density:ℝ)=scale*(6929/10000:ℝ) := by norm_num [scale,density]

theorem signed_real (s : Bool) (z : ℤ) : (signed s z:ℝ)=pol s*(z:ℝ) := by
  cases s <;> simp [signed,pol]

def maskWt (G : Graph n) (edge : Bool) : Weight n :=
  if edge then wt G true else fun x y=>wt G false x y-wt G true x y

theorem mask_symm (G : Graph n) (edge : Bool) (x y : Fin n) :
    maskWt G edge x y=maskWt G edge y x := by
  cases edge <;> simp only [maskWt,Bool.false_eq_true,↓reduceIte,wt_symm G _ x y]

theorem mask_nonneg (G : Graph n) (edge : Bool) (x y : Fin n) : 0≤maskWt G edge x y := by
  cases edge
  · exact sub_nonneg.mpr (closedEdge_le_one _ _ _)
  · exact closedEdge_nonneg _ _ _

theorem eval_mask (G : Graph n) (θ : Phase n) (edge : Bool) (i j f z : ℤ) :
    eval (rawEval G θ) (maskForm edge i j f z)=(z:ℝ)*angular (maskWt G edge) θ i j f := by
  cases edge <;>
    simp only [maskForm,maskWt,Bool.false_eq_true,↓reduceIte,eval_cons,eval_nil,rawEval_moment,
      Int.cast_neg,moment_angular,angular_sub_weight,add_zero]
  ring

theorem pair_gram (G : Graph n) (θ : Phase n) (edge s u : Bool)
    (l : List ((ℤ × ℤ) × List ℤ)) :
    0≤eval (rawEval G θ) (gram (pairForm edge s u) l) := by
  apply gram_positive G θ _ _ ((pair_positive (maskWt G edge) (mask_symm G edge)
    (mask_nonneg G edge) θ s u).mul scale_pos.le)
  intro i j z
  simp only [pairForm,eval_append,eval_mask,signed_real,Int.cast_mul,pairKernel]
  ring

theorem product_gram (G : Graph n) (θ : Phase n) (h : ℤ) (l : List (ℤ × List ℤ)) :
    0≤eval (rawEval G θ) (gram (prodForm h) l) := by
  apply gram_positive G θ _ _ ((positive_product G θ h).mul scale_pos.le)
  intro i j z
  simp only [prodForm,eval_cons,eval_nil,rawEval_moment,Int.cast_mul]
  ring

theorem hessian_gram (G : Graph n) {θ : Phase n} (hm : IsLocalMinimum G θ)
    (h : ℤ) (l : List (ℤ × List ℤ)) :
    0≤eval (rawEval G θ) (gram (hessForm h) l) := by
  apply gram_positive G θ _ _ ((hess_positive G hm h).mul scale_pos.le)
  intro i j z
  simp only [hessForm,eval_cons,eval_nil,rawEval_moment,Int.cast_mul,Int.cast_neg,hessKernel]
  ring

theorem degree_gram (hn : 0<n) (G : Graph n) [DecidableRel G.Adj] (θ : Phase n)
    (hd : ∀i,(6929/10000:ℝ)*(n:ℝ)≤(G.degree i:ℝ)+1)
    (s : Bool) (l : List (ℤ × List ℤ)) :
    0≤eval (rawEval G θ) (gram (degreeForm s) l) := by
  let W : Weight n := fun x y=>wt G true x y-(6929/10000:ℝ)*wt G false x y
  apply gram_positive G θ _ _ ((degree_positive W (row_density hn G _ hd) θ s).mul scale_pos.le)
  intro i j z
  simp only [degreeForm,eval_cons,eval_nil,rawEval_moment,Int.cast_mul,Int.cast_neg,signed_real,
    degreeKernel,W,angular_sub_weight,angular_mul_weight,moment_angular,density_eq]
  ring

theorem loc_gram (hn : 0<n) (G : Graph n) (θ : Phase n) (high edge : Bool)
    (k bound : ℤ) (h : 0≤pol high*((bound:ℝ)-scale*power θ k)) (l : List (ℤ × List ℤ)) :
    0≤eval (rawEval G θ) (gram (locForm high edge k bound) l) := by
  apply gram_positive G θ _ _ ((angular_base_positive hn _ (mask_symm G edge)
    (mask_nonneg G edge) θ).mul h)
  intro i j z
  simp only [locForm,eval_append,eval_mask,Int.cast_mul,Int.cast_neg,signed_real]
  rw [angular_diagonal hn _ (mask_symm G edge) θ k]
  ring

end KuramotoCore.Round12.Quartic
end

#print axioms KuramotoCore.Round12.Quartic.loc_gram
