import GaugeQuarticScalar
import GaugeQuarticCompress

namespace KuramotoCore.Round12.Quartic.Gauge

variable {n : ℕ}

inductive Kind
  | project (missing s t : Bool)
  | vertex (trial : Trial)

def asVertex (u : Pair) : Vertex := (u.1,u.2.2)

def Kind.term : Kind → Pair → Pair → ℤ → KeyForm
  | .project m s t => projectTerm m s t
  | .vertex t => fun u v=>t.term (asVertex u) (asVertex v)

noncomputable def Kind.form (G : Graph n) (θ : Phase n) : Kind → Pair → Pair → ℝ
  | .project m s t => projected (pairWeight G m) θ s t
  | .vertex t => fun u v=>t.form G θ (asVertex u) (asVertex v)

theorem Kind.eval (G : Graph n) (θ : Phase n) (k : Kind) (u v : Pair) (z : ℤ) :
    evalKey (value G θ) (k.term u v z)=(z:ℝ)*k.form G θ u v := by
  cases k with
  | project m s t => exact eval_projectTerm G θ m s t u v z
  | vertex t => exact t.eval_term G θ _ _ z

theorem Kind.clear (V : Key → ℝ) (k : Kind) (u v : Pair) (z : ℤ) :
    evalKey (V ∘ mark .unit) (k.term u v z)=
      evalKey V (k.term (clearPair u) (clearPair v) z) := by
  cases k with
  | project m s t => exact clear_project V m s t u v z
  | vertex t => exact clear_trial V t (asVertex u) (asVertex v) z

theorem Kind.positive (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    (hd : ∀x,0≤av (degreeWeight G x)) (k : Kind) :
    Positive (k.form G θ) := by
  cases k with
  | project m s t => exact projected_positive _ (pairWeight_symm G m) (pairWeight_nonneg G m) θ s t
  | vertex t => exact positive_pullback (t.positive G h hd) asVertex

def ticket (b : Window) (k : Kind) (g : Option Gate) (c : ℕ)
    (u v : Pair) (z : ℤ) : KeyForm :=
  match g with
  | none => k.term u v (z*c)
  | some j => tint (j.marked b) (k.term u v (z*c))

def Safe (b : Window) (l : KeyForm) : Prop :=
  ∀(n : ℕ),0<n → ∀ (G : Graph n) (θ : Phase n),b.Holds θ → IsLocalMinimum G θ →
    (∀x,0≤av (degreeWeight G x)) → 0≤evalKey (value G θ) l

theorem safe_ticket (b : Window) (k : Kind) (g : Option Gate) (c : ℕ)
    (l : List (Pair × List ℤ)) : Safe b (matrix (ticket b k g c) l) := by
  intro n hn G θ hb h hd
  have hp := k.positive G h hd
  cases g with
  | none =>
    refine eval_matrix_nonneg _ _ _ ?_ (hp.mul (Nat.cast_nonneg c)) _
    intro u v z
    rw [ticket,Kind.eval,Int.cast_mul,Int.cast_natCast,mul_assoc]
  | some j =>
    have ht := (positive_pullback hp clearPair).mul
      (mul_nonneg (j.nonneg hb) (Nat.cast_nonneg c))
    refine eval_matrix_nonneg _ _ _ ?_ ht _
    intro u v z
    rw [ticket,tint_value hn G hb.aligned,Kind.clear,Kind.eval,Int.cast_mul,Int.cast_natCast]
    ring

theorem safe_scalar (b : Window) (l : List Scalar) : Safe b (l.flatMap (Scalar.term b)) := by
  intro n hn G θ hb h hd
  rw [evalKey_flatMap]
  apply List.sum_nonneg
  intro x hx
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
  exact s.nonneg hn G hb h hd

theorem Safe.append {b : Window} {l r : KeyForm} (hl : Safe b l) (hr : Safe b r) :
    Safe b (l++r) := by
  intro n hn G θ hb h hd
  rw [evalKey_append]
  exact add_nonneg (hl n hn G θ hb h hd) (hr n hn G θ hb h hd)

theorem Safe.of_dom {b : Window} {l r : KeyForm} (hl : Safe b l) (hr : Dom l r) :
    Safe b r := by
  intro n hn G θ hb h hd
  exact (hl n hn G θ hb h hd).trans (hr n hn G θ hb.aligned)

theorem Safe.exclusion {b : Window} {l : KeyForm} (hl : Safe b l)
    (hc : checkKeys b.firstHi 2284 10000 l=true) (hi : 0<b.firstHi)
    (hn : 0<n) (G : Graph n) {θ : Phase n} (hb : b.Holds θ)
    (h : IsLocalMinimum G θ) (hd : ∀x,0≤av (degreeWeight G x)) : False :=
  not_le_of_gt (checkKeys_negative G hn hb.aligned (hb.bounds hi) hc) (hl n hn G θ hb h hd)

end KuramotoCore.Round12.Quartic.Gauge

#print axioms KuramotoCore.Round12.Quartic.Gauge.safe_ticket
#print axioms KuramotoCore.Round12.Quartic.Gauge.Safe.exclusion
