import SmallSignSquare

namespace KuramotoCore.Round12.SmallSign
noncomputable section

def checkCritical (l : Terms Coeff) (q m : Coeff) (t : Cert) : Bool :=
  let u := first .forward l 3 false
  let v := first .forward l 3 true
  ready l 3 && sqReady q m &&
    walkTwo t (start u) (start v) (start (u+sqAdd q)) (start (v+sqSub q))

variable {l : Terms Coeff} {q m : Coeff} {r s x y : ℝ} {t u : Cert} {k : ℕ}

theorem diff_add (a b c d : Mat) (r s : ℝ) :
    diff (fun i=>a i+c i) (fun i=>b i+d i) r s=diff a b r s+diff c d r s := by
  simp only [diff,dot_add]
  ring

theorem critical (h : checkCritical l q m t) (hj : Critical l q m)
    (hr : 0≤ r) (hr' : r≤1) (hs : 0≤s) (hs' : s≤1) : 0≤ radial .forward l r s := by
  simp only [checkCritical,Bool.and_eq_true] at h
  have hc := ready_checked h.1.1
  have ha := first_one h.1.1 .forward false
  have hb := first_one h.1.1 .forward true
  obtain ⟨hq,hm⟩ := sq_light h.1.2
  have hv := positive_two ha.setup hb.setup (ha.add hq) (hb.add hm) h.2 hr hr' hs hs'
  apply radial_of_ge hc hr hr' hs hs'
  rw [critical_trim hc hj hs hs',mul_add]
  have hd := diff_le .forward l 3 hr hs
  obtain ⟨ha',hb'⟩ := minor_le h.1.2 s
  rcases hv with ht|ht
  · exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ha')) (ht.trans hd)
  · rw [diff_add,sq_diff] at ht
    rw [add_comm,mul_left_comm ((scale:ℝ)^2)]
    exact ht.trans (add_le_add hd (mul_le_mul_of_nonneg_left hb' (sq_nonneg _)))

def Nonnegative (l : Terms Coeff) :=
  ∀ x y : ℝ, 0≤x → x≤1 → 0≤y → y≤1 → 0≤evalTerms Coeff.val x y l

theorem covered
    (hf : ∀ {r s : ℝ}, 0≤ r → r≤1 → 0≤s → s≤1 → 0≤ radial .forward l r s)
    (hr : ∀ {r s : ℝ}, 0≤ r → r≤1 → 0≤s → s≤1 → 0≤ radial .reverse l r s) :
    Nonnegative l := by
  intro x y hx hx' hy hy'
  have hxy {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (h : a≤b) :
      0≤a/b ∧ a/b≤1 ∧ b*(a/b)=a := by
    rcases hb.eq_or_lt with hb|hb
    · subst b
      simp [le_antisymm h ha]
    exact ⟨div_nonneg ha hb.le,div_le_one_of_le₀ h hb.le,mul_div_cancel₀ _ hb.ne'⟩
  rcases le_total y x with h|h
  · obtain ⟨hu,hv,he⟩ := hxy hy hx h
    simpa only [radial,Mode.X,Mode.Y,he] using hf hx hx' hu hv
  · obtain ⟨hu,hv,he⟩ := hxy hx hy h
    simpa only [radial,Mode.X,Mode.Y,he] using hr hy hy' hu hv

theorem plain (h : check .plain l 0 t) : Nonnegative l :=
  fun _ _ hx hx' hy hy'=>ordinary h (by simp) hx hx' hy hy'

theorem regular (hf : check .forward l k t) (hr : check .reverse l k u)
    (hj : Vanishes .forward l k) (hk : Vanishes .reverse l k) : Nonnegative l :=
  covered (ordinary hf (fun _=>hj)) (ordinary hr (fun _=>hk))

theorem special (hf : checkCritical l q m t) (hr : check .reverse l 2 u)
    (hj : Critical l q m) (hk : Vanishes .reverse l 2) : Nonnegative l :=
  covered (critical hf hj) (ordinary hr (fun _=>hk))

end

#print axioms checkCritical
#print axioms diff_add
#print axioms critical
#print axioms Nonnegative
#print axioms covered
#print axioms plain
#print axioms regular
#print axioms special

end KuramotoCore.Round12.SmallSign
