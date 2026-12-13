import GaugeQuarticGram

namespace KuramotoCore.Round12.Quartic.Gauge

def Dom (l r : KeyForm) : Prop :=
  ∀(n : ℕ),0<n → ∀(G : Graph n) (θ : Phase n),Aligned θ →
    evalKey (value G θ) l≤evalKey (value G θ) r

theorem Dom.refl (l : KeyForm) : Dom l l := fun _ _ _ _ _=>le_rfl

theorem Dom.trans {l m r : KeyForm} (h : Dom l m) (k : Dom m r) : Dom l r :=
  fun n hn G θ ha=>(h n hn G θ ha).trans (k n hn G θ ha)

theorem Dom.append {l r t u : KeyForm} (h : Dom l r) (k : Dom t u) : Dom (l++t) (r++u) := by
  intro n hn G θ ha
  rw [evalKey_append,evalKey_append]
  exact add_le_add (h n hn G θ ha) (k n hn G θ ha)

def canonical (l : KeyForm) : KeyForm := l.map (fun p=>(p.1,normKey p.2))
def negative (l : KeyForm) : KeyForm := l.map (fun p=>(-p.1,p.2))

theorem eval_canonical {n : ℕ} (G : Graph n) {θ : Phase n} (ha : Aligned θ)
    (l : KeyForm) : evalKey (value G θ) (canonical l)=evalKey (value G θ) l := by
  simp only [evalKey,canonical,List.map_map,Function.comp_def,value_normKey G ha]

theorem eval_negative (v : Key → ℝ) (l : KeyForm) :
    evalKey v (negative l)= -evalKey v l := by
  induction l with
  | nil => simp [negative]
  | cons p l ih =>
    rw [show negative (p::l)=(-p.1,p.2)::negative l by rfl,evalKey_cons,evalKey_cons,ih]
    simp only [Int.cast_neg]
    ring

def joinCheck (l r : KeyForm) : Bool :=
  decide ((collect (canonical (l++negative r))).upper≤0)

theorem join_sound {l r : KeyForm} (h : joinCheck l r=true) : Dom l r := by
  intro n hn G θ ha
  have hs : (collect (canonical (l++negative r))).upper≤0 := of_decide_eq_true h
  have hw := Table.value_le_upper (value_abs hn G θ) (value_const hn G θ)
    (collect (canonical (l++negative r)))
  rw [collect_value,eval_canonical G ha,evalKey_append,eval_negative] at hw
  have hz : ((collect (canonical (l++negative r))).upper:ℝ)≤0 := by exact_mod_cast hs
  linarith only [hw,hz]

variable {α : Type}

def prefixRows (f : α → α → ℤ → KeyForm) : ℕ → List (α × List ℤ) → KeyForm
  | k+1,x::l => f x.1 x.1 (dot x.2 x.2) ++ off f x l ++ prefixRows f k l
  | _,_ => []

theorem prefix_split (f : α → α → ℤ → KeyForm) (k : ℕ) (l : List (α × List ℤ)) :
    matrix f l=prefixRows f k l ++ matrix f (l.drop k) := by
  induction k generalizing l with
  | zero => simp [prefixRows]
  | succ k ih =>
    cases l with
    | nil => simp [matrix,prefixRows]
    | cons x l =>
      rw [matrix,prefixRows,List.drop_succ_cons,ih]
      simp only [List.append_assoc]

theorem Dom.split {f : α → α → ℤ → KeyForm} {k : ℕ} {l : List (α × List ℤ)}
    {r s : KeyForm} (hr : Dom (prefixRows f k l) r) (hs : Dom (matrix f (l.drop k)) s) :
    Dom (matrix f l) (r++s) := by
  rw [prefix_split f k l]
  exact hr.append hs

end KuramotoCore.Round12.Quartic.Gauge

#print axioms KuramotoCore.Round12.Quartic.Gauge.join_sound
