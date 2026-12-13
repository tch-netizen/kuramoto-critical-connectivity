import ArcDigits

namespace KuramotoCore.Round12.Arc.Digits

def times (l m : Monos) : Monos :=
  l.flatMap fun a => m.map fun b => (a.1 + b.1, a.2 + b.2)

section
variable {R : Type} [CommSemiring R] (x y : R)

@[simp] theorem ev_add (l m : Monos) : ev (l ++ m) x y = ev l x y + ev m x y := by
  simp [ev]

@[simp] theorem ev_mul (l m : Monos) : ev (times l m) x y = ev l x y * ev m x y := by
  induction l with
  | nil => simp [times, ev]
  | cons a l ih =>
    have hm : ev (m.map (fun b => (a.1+b.1,a.2+b.2))) x y =
        (x^a.1*y^a.2)*ev m x y := by
      clear ih
      induction m with
      | nil => simp [ev]
      | cons b m ih' =>
        simp only [ev, List.map_cons, List.sum_cons, pow_add] at ih' ⊢
        rw [ih']
        ring
    rw [show times (a::l) m = m.map (fun b => (a.1+b.1,a.2+b.2)) ++ times l m by
        simp [times], ev_add, hm, ih, show ev (a::l) x y = x^a.1*y^a.2+ev l x y by rfl,
        add_mul]

@[simp] theorem ev_const (n : ℕ) : ev (List.replicate n (0,0)) x y = (n : R) := by
  induction n <;> simp_all [List.replicate_succ,ev,add_comm]

end

inductive E where
  | x
  | y
  | lit (n : ℕ)
  | add (e f : E)
  | sub (e f : E)
  | mul (e f : E)

namespace E

instance (n : ℕ) : OfNat E n := ⟨E.lit n⟩
instance : Add E := ⟨add⟩
instance : Sub E := ⟨sub⟩
instance : Mul E := ⟨mul⟩

def channels (X Y : ℕ) : E → ℕ × ℕ
  | x => (X,0)
  | y => (Y,0)
  | lit n => (n,0)
  | add e f =>
    let a := channels X Y e
    let b := channels X Y f
    (a.1+b.1,a.2+b.2)
  | sub e f =>
    let a := channels X Y e
    let b := channels X Y f
    (a.1+b.2,a.2+b.1)
  | mul e f =>
    let a := channels X Y e
    let b := channels X Y f
    (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1)

noncomputable def val (X Y : ℝ) : E → ℝ
  | x => X
  | y => Y
  | lit n => n
  | add e f => val X Y e + val X Y f
  | sub e f => val X Y e - val X Y f
  | mul e f => val X Y e * val X Y f

theorem represented (e : E) : ∃ l m : Monos,
    (∀ X Y, channels X Y e = (ev l X Y,ev m X Y)) ∧
    ∀ X Y, val X Y e = ev l X Y - ev m X Y := by
  induction e with
  | x => exact ⟨[(1,0)], [], by simp [channels,ev], by simp [val,ev]⟩
  | y => exact ⟨[(0,1)], [], by simp [channels,ev], by simp [val,ev]⟩
  | lit n =>
    refine ⟨List.replicate n (0,0), [], ?_, ?_⟩
    · intro X Y; rw [channels, ev_const, Nat.cast_id]; rfl
    · intro X Y; rw [val,ev_const, show ev [] X Y = 0 from rfl, sub_zero]
  | add e f he hf =>
    obtain ⟨l,m,hl,hm⟩ := he
    obtain ⟨s,t,hs,ht⟩ := hf
    refine ⟨l++s,m++t,by simp [channels,hl,hs],?_⟩
    intro X Y
    simp only [val,hm,ht,ev_add]
    ring
  | sub e f he hf =>
    obtain ⟨l,m,hl,hm⟩ := he
    obtain ⟨s,t,hs,ht⟩ := hf
    refine ⟨l++t,m++s,by simp [channels,hl,hs],?_⟩
    intro X Y
    simp only [val,hm,ht,ev_add]
    ring
  | mul e f he hf =>
    obtain ⟨l,m,hl,hm⟩ := he
    obtain ⟨s,t,hs,ht⟩ := hf
    refine ⟨times l s ++ times m t, times l t ++ times m s,by simp [channels,hl,hs],?_⟩
    intro X Y
    simp only [val,hm,ht,ev_add,ev_mul]
    ring

def check (B d n : ℕ) (e : E) : Bool :=
  let a := channels 1 1 e
  let b := channels B 1 e
  let c := channels B (B^d) e
  decide (a.1 < B) && decide (a.2 < B) &&
    decide (b.1 < B^d) && decide (b.2 < B^d) && verify B n c.1 c.2

theorem sound {e : E} {B d n : ℕ} (h : check B d n e) {X Y : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) : 0 ≤ val X Y e := by
  obtain ⟨l,m,he,hv⟩ := represented e
  simp only [check, he, ev_len, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl,hm⟩,hd⟩,hd'⟩,hpass⟩ := h
  have hB : 0 < B := by omega
  rw [ev_pack,ev_pack] at hpass
  rw [hv, sub_nonneg, ev_pack_real B d l hB hd, ev_pack_real B d m hB hd']
  exact eval_mono _ _ (by simpa [pack] using hl) (by simpa [pack] using hm) hpass _
    (by intro i; positivity)

@[simp] theorem val_x (X Y : ℝ) : val X Y x = X := rfl
@[simp] theorem val_y (X Y : ℝ) : val X Y y = Y := rfl
@[simp] theorem val_lit (X Y : ℝ) (n : ℕ) : val X Y (lit n) = n := rfl
@[simp] theorem val_num (X Y : ℝ) (n : ℕ) :
    val X Y (no_index (OfNat.ofNat n : E)) = (n : ℝ) := rfl
@[simp] theorem val_add (X Y : ℝ) (e f : E) : val X Y (e+f) = val X Y e + val X Y f := rfl
@[simp] theorem val_sub (X Y : ℝ) (e f : E) : val X Y (e-f) = val X Y e - val X Y f := rfl
@[simp] theorem val_mul (X Y : ℝ) (e f : E) : val X Y (e*f) = val X Y e * val X Y f := rfl

def pw (e : E) : ℕ → E
  | 0 => 1
  | n+1 => pw e n * e

instance : Pow E ℕ := ⟨pw⟩

@[simp] theorem val_pow (X Y : ℝ) (e : E) (n : ℕ) : val X Y (e^n) = (val X Y e)^n := by
  induction n with
  | zero => change (↑(1:ℕ) : ℝ) = _; simp
  | succ n ih => rw [show e^(n+1) = e^n * e by rfl,val_mul,ih,pow_succ]

end E
end KuramotoCore.Round12.Arc.Digits

#print axioms KuramotoCore.Round12.Arc.Digits.E.sound

