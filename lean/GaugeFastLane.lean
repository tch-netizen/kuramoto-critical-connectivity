import GaugeFastWords

namespace KuramotoCore.Round12.Quartic.Gauge.Fast.Wide

def atIndex (j : ℤ) (i : ℕ) : Pair :=
  (((i%17:ℕ):ℤ),4*((i/17%4:ℕ):ℤ)-((i%17:ℕ):ℤ)-j,j)

def lane (j k : ℤ) (n : ℕ) : Pair :=
  let z := (n:ℤ)-115+16
  let x := z%33-16
  (x,4*(z/33)-x-j+k,j)

def pairOut (missing : Bool) (scale : ℕ) (j k : ℤ) (o : Output) : KeyForm :=
  o.flatMap fun p => pairTerm missing (lane j k p.1) (0,0,k) (scale*p.2)

theorem lane_eq (j k : ℤ) (a b : ℕ) :
    lane j k (loc a+(115-loc b)) =
      ((atIndex j a).1-(atIndex k b).1,(atIndex j a).2.1-(atIndex k b).2.1,j) := by
  unfold lane atIndex loc
  dsimp only
  congr 1
  · omega
  congr 1
  omega

variable {n : ℕ}

theorem pairGram_lane (W : Weight n) (θ : Phase n) (j k : ℤ) (a b : ℕ) :
    pairGram W θ (lane j k (loc a+(115-loc b))) (0,0,k) =
      pairGram W θ (atIndex j a) (atIndex k b) := by
  rw [lane_eq]
  simp only [pairGram,sub_zero]
  rfl

theorem pairOut_value (G : Graph n) (θ : Phase n) (missing : Bool) (scale : ℕ)
    (j k : ℤ) (o : Output) :
    evalKey (value G θ) (pairOut missing scale j k o) =
      scale * lin o (fun i => pairGram (pairWeight G missing) θ (lane j k i) (0,0,k)) := by
  induction o with
  | nil => simp [pairOut,lin_nil]
  | cons p o ih =>
    rw [show pairOut missing scale j k (p::o) =
      pairTerm missing (lane j k p.1) (0,0,k) (scale*p.2) ++ pairOut missing scale j k o
        from rfl,evalKey_append,eval_pairTerm,ih,lin_cons]
    push_cast
    ring

abbrev Column := ℤ × List Word

noncomputable def band (K : Pair → Pair → ℝ) (a b : Column) : ℝ :=
  cross (fun i j => K (atIndex a.1 i) (atIndex b.1 j)) a.2 b.2

theorem pairOut_eq (G : Graph n) (θ : Phase n) (missing : Bool) (scale : ℕ)
    (a b : Column) (o : Output) (h : valid a.2 b.2 o=true) :
    evalKey (value G θ) (pairOut missing scale a.1 b.1 o) =
      scale * band (pairGram (pairWeight G missing) θ) a b := by
  rw [pairOut_value,← valid_eq h]
  simp only [band,pairGram_lane]

end KuramotoCore.Round12.Quartic.Gauge.Fast.Wide

#print axioms KuramotoCore.Round12.Quartic.Gauge.Fast.Wide.pairOut_eq
