import GaugeQuarticMark
import GaugeQuarticPairForm
import GaugeQuarticVertexForm

namespace KuramotoCore.Round12.Quartic.Gauge

variable {α β : Type} {n : ℕ}

theorem positive_pullback {K : α → α → ℝ} (hp : Positive K) (f : β → α) :
    Positive (fun i j=>K (f i) (f j)) := by
  refine ⟨fun i j=>hp.symm (f i) (f j),fun w=>?_⟩
  simpa only [bil_formula,List.map_map,Function.comp_def] using
    hp.pos (w.map (fun x=>(f x.1,x.2)))

def clearPair (u : Pair) : Pair := (u.1,u.2.1,0)
def clearVertex (u : Vertex) : Vertex := (u.1,0)

theorem clear_project (v : Key → ℝ) (missing s t : Bool) (u w : Pair) (z : ℤ) :
    evalKey (v ∘ mark .unit) (projectTerm missing s t u w z)=
      evalKey v (projectTerm missing s t (clearPair u) (clearPair w) z) := by
  cases missing <;> simp only [projectTerm,evalKey_append,pairTerm,evalKey_cons,
    evalKey_nil,Function.comp_apply,mark,key,exchange,reverseSign,clearPair,
    Bool.false_eq_true,↓reduceIte,mul_zero,neg_zero]

theorem clear_trial (v : Key → ℝ) (t : Trial) (u w : Vertex) (z : ℤ) :
    evalKey (v ∘ mark .unit) (t.term u w z)=
      evalKey v (t.term (clearVertex u) (clearVertex w) z) := by
  cases t <;> simp only [Trial.term,degreeTerm,crossTerm,hessTerm,evalKey_cons,
    evalKey_nil,Function.comp_apply,mark,key,clearVertex,mul_zero,neg_zero]

theorem tint_project_nonneg (hn : 0<n) (G : Graph n) {θ : Phase n} (ha : Aligned θ)
    {w : Marked} (hw : 0≤totalAmount θ w) (missing s t : Bool) (l : List (Pair × List ℤ)) :
    0≤evalKey (value G θ) (tint w (matrix (projectTerm missing s t) l)) := by
  rw [tint_value hn G ha]
  have hp := positive_pullback (projected_positive _ (pairWeight_symm G missing)
    (pairWeight_nonneg G missing) θ s t) clearPair
  refine mul_nonneg hw (eval_matrix_nonneg _ _ _ ?_ hp l)
  intro u v z
  rw [clear_project,eval_projectTerm]

theorem tint_trial_nonneg (hn : 0<n) (G : Graph n) {θ : Phase n} (ha : Aligned θ)
    (h : IsLocalMinimum G θ) (hd : ∀x,0≤av (degreeWeight G x))
    {w : Marked} (hw : 0≤totalAmount θ w) (t : Trial) (l : List (Vertex × List ℤ)) :
    0≤evalKey (value G θ) (tint w (matrix t.term l)) := by
  rw [tint_value hn G ha]
  have hp := positive_pullback (t.positive G h hd) clearVertex
  refine mul_nonneg hw (eval_matrix_nonneg _ _ _ ?_ hp l)
  intro u v z
  rw [clear_trial,Trial.eval_term]

end KuramotoCore.Round12.Quartic.Gauge

#print axioms KuramotoCore.Round12.Quartic.Gauge.tint_project_nonneg
#print axioms KuramotoCore.Round12.Quartic.Gauge.tint_trial_nonneg
