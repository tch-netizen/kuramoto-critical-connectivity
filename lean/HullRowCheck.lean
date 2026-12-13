import HullTrig

namespace KuramotoCore.Round12.Hull
open Arc.Digits

/-- Test the linear form after clearing the seventh power of the positive
denominator. A unit of strict slack is removed from the constant term. -/
def testRay (w : Fin 15 → ℤ) (k : Fin 4) (u v : E) : Bool :=
  E.check (2^128) 15 15 (edot (ray k u v).vec (fun i=>zi (w i))-1)

def testSpan (w : Fin 15 → ℤ) (k : Fin 4) (j d : ℕ) : Bool :=
  testRay w k (E.lit j + E.lit (j+1)*E.x) (E.lit d*(1+E.x))

/-- A half-open interval is accepted directly or via its two dyadic children. -/
def testDyadic (w : Fin 15 → ℤ) (k : Fin 4) : ℕ → ℕ → ℕ → Bool
  | 0,j,d => testSpan w k j d
  | n+1,j,d => testSpan w k j d ||
      (testDyadic w k n (2*j) (2*d) && testDyadic w k n (2*j+1) (2*d))

def testCircle (w : Fin 15 → ℤ) (k : Fin 4) : Bool :=
  testDyadic w k 2 0 1 && testRay w k 1 1

private theorem dyadic_cover {w : Fin 15 → ℤ} {k : Fin 4} {n j d : ℕ}
    (h : testDyadic w k n j d) (hd : 0<d) {r : ℝ} (ha : (j:ℝ)≤r*d) (hb : r*d<j+1) :
    ∃ (u v : E) (X : ℝ), 0≤X ∧ 0<E.val X 0 v ∧ E.val X 0 u=r*E.val X 0 v ∧ testRay w k u v := by
  have direct (i m : ℕ) (hm : 0<m) (hl : (i:ℝ)≤r*m) (hr : r*m < i+1) (hh : testSpan w k i m) :
      ∃ (u v : E) (X : ℝ), 0≤X ∧ 0<E.val X 0 v ∧ E.val X 0 u=r*E.val X 0 v ∧ testRay w k u v := by
    let X := (r*m-i)/(i+1-r*m)
    have hx : 0≤X := div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hr).le
    refine ⟨_,_,X,hx,?_,?_,hh⟩
    · have : 0<(m:ℝ) := by exact_mod_cast hm
      norm_num
      positivity
    · have he : X*(i+1-r*m)=r*m-i := div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
      norm_num
      linarith only [he]
  induction n generalizing j d with
  | zero => exact direct j d hd ha hb h
  | succ n ih =>
    rw [testDyadic,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with hh|⟨hl,hr⟩
    · exact direct j d hd ha hb hh
    rcases lt_or_ge (r*(2*d)) (2*j+1) with hh|hh
    · apply ih hl (by omega) <;> push_cast <;> linarith only [ha,hh]
    · apply ih hr (by omega) <;> push_cast <;> linarith only [hb,hh]

noncomputable def poly (w : Fin 15 → ℤ) (x : ℝ) : ℝ :=
  dotProduct (b7 x) (fun i=>(w i:ℝ))

theorem testCircle_sound {w : Fin 15 → ℤ} (h : ∀ k,testCircle w k) (x : ℝ) :
    0 < poly w x := by
  obtain ⟨k,r,ha,hb,hc⟩ := chart x
  have hk := h k
  rw [testCircle,Bool.and_eq_true] at hk
  obtain ⟨hd,he⟩ := hk
  have hw : ∃ (u v : E) (X : ℝ), 0≤X ∧ 0<E.val X 0 v ∧ E.val X 0 u=r*E.val X 0 v ∧
      testRay w k u v := by
    rcases hb.eq_or_lt with h₁|h₁
    · exact ⟨1,1,0,le_rfl,by norm_num,by norm_num [h₁],he⟩
    · exact dyadic_cover hd (by decide) (by simpa using ha : ((0:ℕ):ℝ)≤r*↑(1:ℕ)) (by simpa using h₁)
  obtain ⟨u,v,X,hX,hv,hu,hw'⟩ := hw
  obtain ⟨L,hL,ht⟩ := hc u v X 0 hv hu
  unfold testRay at hw'
  have hs := E.sound hw' hX le_rfl
  have hg : (fun i=>E.val X 0 ((ray k u v).vec i)) = L^7 • b7 x := funext (rep_vec ht)
  simp only [E.val_sub,val_edot,hg,val_zi,smul_dotProduct,smul_eq_mul,E.val_num,
    Nat.cast_one] at hs
  apply pos_of_mul_pos_right _ (pow_nonneg hL.le 7)
  change 0<L^7*dotProduct (b7 x) (fun i=>(w i:ℝ))
  linarith only [hs]

#print axioms testRay
#print axioms testSpan
#print axioms testDyadic
#print axioms testCircle
#print axioms poly
#print axioms testCircle_sound

end KuramotoCore.Round12.Hull
