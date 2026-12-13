import GaugeQuarticSpin
import GaugeQuarticGram

namespace KuramotoCore.Round12.Quartic.Gauge

def degreeTerm (u v : Vertex) (z : ℤ) : KeyForm :=
  [(z*10000,key true (u.1-v.1) 0 u.2 (-v.2)),(-z*6929,key false (u.1-v.1) 0 u.2 (-v.2))]

def crossTerm (u v : Vertex) (z : ℤ) : KeyForm :=
  [(z,key false u.1 (-v.1) u.2 (-v.2))]

def hessTerm (u v : Vertex) (z : ℤ) : KeyForm :=
  [(z,key true (u.1-v.1+1) (0-1) u.2 (-v.2)),
   (z,key true (u.1-v.1-1) (0+1) u.2 (-v.2)),
   (-z,key true (u.1+1) (-v.1-1) u.2 (-v.2)),
   (-z,key true (u.1-1) (-v.1+1) u.2 (-v.2))]

variable {n : ℕ}
open Projective

noncomputable def degreeWeight (G : Graph n) : Weight n :=
  fun x y=>wt G true x y-(6929/10000)*wt G false x y

theorem eval_degreeTerm (G : Graph n) (θ : Phase n) (u v : Vertex) (z : ℤ) :
    evalKey (value G θ) (degreeTerm u v z) =
      (z:ℝ)*(10000*degreeGram (degreeWeight G) θ u v) := by
  unfold degreeGram degreeWeight
  simp only [degreeTerm,evalKey_cons,evalKey_nil,value_key,
    angular4_sub,angular4_mul,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
  ring

theorem eval_crossTerm (G : Graph n) (θ : Phase n) (u v : Vertex) (z : ℤ) :
    evalKey (value G θ) (crossTerm u v z) =
      (z:ℝ)*crossGram (wt G false) θ u v := by
  simp only [crossTerm,crossGram,evalKey_cons,evalKey_nil,value_key,add_zero]

theorem eval_hessTerm (G : Graph n) (θ : Phase n) (u v : Vertex) (z : ℤ) :
    evalKey (value G θ) (hessTerm u v z) =
      (z:ℝ)*hessGram G θ u v := by
  simp only [hessTerm,hessGram,evalKey_cons,evalKey_nil,value_key,Int.cast_neg]
  ring

inductive Trial
  | degree
  | cross
  | hess

def Trial.term : Trial → Vertex → Vertex → ℤ → KeyForm
  | .degree => degreeTerm
  | .cross => crossTerm
  | .hess => hessTerm

noncomputable def Trial.form (G : Graph n) (θ : Phase n) : Trial → Vertex → Vertex → ℝ
  | .degree => fun u v=>10000*degreeGram (degreeWeight G) θ u v
  | .cross => crossGram (wt G false) θ
  | .hess => hessGram G θ

theorem Trial.eval_term (G : Graph n) (θ : Phase n) (t : Trial)
    (u v : Vertex) (z : ℤ) :
    evalKey (value G θ) (t.term u v z)=(z:ℝ)*t.form G θ u v := by
  cases t
  · exact eval_degreeTerm G θ u v z
  · exact eval_crossTerm G θ u v z
  · exact eval_hessTerm G θ u v z

theorem Trial.positive (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    (hd : ∀x,0≤av (degreeWeight G x)) (t : Trial) :
    Positive (t.form G θ) := by
  cases t
  · exact (degreeGram_positive _ hd θ).mul (by norm_num : (0:ℝ)≤10000)
  · exact crossGram_positive G θ
  · exact hessGram_positive G h

theorem Trial.nonneg (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    (hd : ∀x,0≤av (degreeWeight G x)) (t : Trial) (l : List (Vertex × List ℤ)) :
    0≤evalKey (value G θ) (matrix t.term l) :=
  eval_matrix_nonneg _ _ _ (t.eval_term G θ) (t.positive G h hd) l

end KuramotoCore.Round12.Quartic.Gauge

#print axioms KuramotoCore.Round12.Quartic.Gauge.Trial.nonneg
