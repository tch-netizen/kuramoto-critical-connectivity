import GaugeQuarticAngular

noncomputable section
namespace KuramotoCore.Round12.Quartic.Gauge

variable {α : Type}

def signZ (s : Bool) : ℤ := if s then 1 else -1

theorem signZ_cast (s : Bool) : (signZ s:ℝ)=pol s := by
  cases s <;> norm_num [signZ,pol]

def mirrored (w : List (α × ℤ)) (g : α → α) (s : Bool) :=
  w ++ w.map (fun p=>(g p.1,signZ s*p.2))

theorem lin_mirrored (w : List (α × ℤ)) (g : α → α) (s : Bool) (f : α → ℝ) :
    lin (mirrored w g s) f=lin w f+pol s*lin w (fun i=>f (g i)) := by
  rw [←lin_mul]
  simp only [lin,mirrored,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    Int.cast_mul,signZ_cast,mul_assoc,mul_left_comm]

def twist (K : α → α → ℝ) (g : α → α) (s : Bool) (i j : α) :=
  K i j+pol s*K i (g j)

theorem twist_positive {K : α → α → ℝ} (hk : Positive K) (g : α → α) (s : Bool)
    (he : ∀i j,K (g i) j=K i (g j)) (hg : ∀i,g (g i)=i) :
    Positive (twist K g s) := by
  constructor
  · intro i j
    unfold twist
    rw [hk.symm i j,hk.symm i (g j),he]
  intro w
  have hh := hk.pos (mirrored w g s)
  have h1 (i : α) :
      lin (mirrored w g s) (K i)=lin w (twist K g s i) := by
    rw [lin_mirrored]
    unfold twist
    simp only [lin_add,lin_mul]
  have h2 (i : α) :
      lin (mirrored w g s) (K (g i))=pol s*lin w (twist K g s i) := by
    rw [lin_mirrored]
    have hkf : K (g i)=(fun j=>K i (g j)) := funext (he i)
    rw [hkf]
    unfold twist
    cases s <;> simp only [lin_add,lin_mul,hg,pol,Bool.false_eq_true,↓reduceIte] <;> ring
  rw [bil,lin_mirrored] at hh
  change 0≤lin w (fun i=>lin w (twist K g s i))
  simp only [h2,h1,lin_mul] at hh
  cases s <;> simp only [pol,Bool.false_eq_true,↓reduceIte] at hh <;> linarith only [hh]

def exchange (u : Pair) : Pair := (u.2.1,u.1,u.2.2)
def reverseSign (u : Pair) : Pair := (-u.1,-u.2.1,-u.2.2)

variable {n : ℕ}

theorem exchange_invariance (W : Weight n) (hw : ∀x y,W x y=W y x)
    (θ : Phase n) (u v : Pair) :
    pairGram W θ (exchange u) v=pairGram W θ u (exchange v) := by
  unfold pairGram angular4
  rw [int_flip W hw]
  apply int_congr
  intro x y z w
  simp only [osc4,exchange]
  congr 1
  ring

theorem reverse_invariance (W : Weight n) (θ : Phase n) (u v : Pair) :
    pairGram W θ (reverseSign u) v=pairGram W θ u (reverseSign v) := by
  unfold pairGram angular4
  apply int_congr
  intro x y z w
  simp only [osc4,reverseSign]
  rw [← Real.cos_neg]
  push_cast
  congr 1
  ring

def projected (W : Weight n) (θ : Phase n) (s t : Bool) :=
  twist (twist (pairGram W θ) exchange s) reverseSign t

theorem projected_positive (W : Weight n) (hw : ∀x y,W x y=W y x)
    (hp : ∀x y,0≤W x y) (θ : Phase n) (s t : Bool) :
    Positive (projected W θ s t) := by
  have hs := twist_positive (pairGram_positive W hp θ) exchange s
    (exchange_invariance W hw θ) (by intro i; rfl)
  apply twist_positive hs reverseSign t
  · intro i j
    simp only [twist,reverse_invariance]
    rfl
  · intro i
    simp [reverseSign]

end KuramotoCore.Round12.Quartic.Gauge
end

#print axioms KuramotoCore.Round12.Quartic.Gauge.projected_positive
