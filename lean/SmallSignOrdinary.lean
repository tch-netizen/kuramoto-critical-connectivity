import SmallSignLeading

namespace KuramotoCore.Round12.SmallSign
open Finset
noncomputable section

def Light (a : Mat) (w : ℕ) : Prop := mass a ≤ 2^254 ∧ word a=w

def Setup (a : Mat) (w : ℕ) : Prop := mass a ≤ 2^255 ∧ word a=w

variable {a b c d : Mat} {u v w z : ℕ} {l : Terms Coeff} {χ : Mode}
    {k : ℕ} {t : Cert} {r s : ℝ}

theorem Light.setup (ha : Light a u) : Setup a u :=
  ⟨ha.1.trans (by decide +kernel),ha.2⟩

theorem Light.add (ha : Light a u) (hb : Light b v) :
    Setup (fun p=>a p+b p) (u+v) := by
  constructor
  · rw [mass,sum_add_distrib]
    exact Nat.add_le_add ha.1 hb.1
  · rw [word_add,ha.2,hb.2]

theorem Setup.good (ha : Setup a u) :
    (∀ i, prep a i<B) ∧ start u=word (prep a) := by
  refine ⟨fun i=>lt_of_le_of_lt ((mass_le _ i).trans (prep_bound ha.1)) ?_,?_⟩
  · decide +kernel
  · rw [←ha.2,prep_word ha.1]

theorem positive (ha : Setup a u) (hb : Setup b v)
    (h : walk t (start u) (start v)) (hr : 0≤ r) (hr' : r≤1)
    (hs : 0≤s) (hs' : s≤1) : 0≤diff a b r s := by
  rw [ha.good.2,hb.good.2] at h
  exact sub_nonneg.mpr (accept_prep (walk_good ha.good.1 hb.good.1 h
    _ _ _ _ hr (sub_nonneg.mpr hr') hs (sub_nonneg.mpr hs')))

theorem positive_two (ha : Setup a u) (hb : Setup b v)
    (hc : Setup c w) (hd : Setup d z)
    (h : walkTwo t (start u) (start v) (start w) (start z)) (hr : 0≤ r) (hr' : r≤1)
    (hs : 0≤s) (hs' : s≤1) : 0≤diff a b r s ∨ 0≤diff c d r s := by
  rw [ha.good.2,hb.good.2,hc.good.2,hd.good.2] at h
  exact (walk_two_good ha.good.1 hb.good.1 hc.good.1 hd.good.1 h
    _ _ _ _ hr (sub_nonneg.mpr hr') hs (sub_nonneg.mpr hs')).imp
    (fun hu=>sub_nonneg.mpr (accept_prep hu)) (fun hu=>sub_nonneg.mpr (accept_prep hu))

def ready (l : Terms Coeff) (k : ℕ) : Bool :=
  checked l && decide (k ≤ 41) &&
    decide (feature false 1 1 l ≤ 2^254) && decide (feature true 1 1 l ≤ 2^254)

def first (χ : Mode) (l : Terms Coeff) (k : ℕ) (neg : Bool) : ℕ :=
  (feature neg (baseX χ) (baseY χ) l &&& suffixMask true k)

theorem ready_checked (h : ready l k) : checked l := by
  simp only [ready,Bool.and_eq_true] at h
  exact h.1.1.1

theorem first_one (h : ready l k) (χ : Mode) (neg : Bool) :
    Light (trimmed k (grid χ neg l)) (first χ l k neg) := by
  have hc := ready_checked h
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at h
  have hu : mass (grid χ neg l)≤2^254 := by
    rw [grid_mass χ hc]
    cases neg
    · exact h.1.2
    · exact h.2
  constructor
  · apply le_trans _ hu
    apply sum_le_sum
    intro i _
    unfold trimmed
    split <;> simp
  · rw [first,←grid_word χ hc,←word_suffix true k h.1.1.2]
    have hd (i : Idx) : grid χ neg l i<B :=
      lt_of_le_of_lt ((mass_le _ i).trans hu) (by decide +kernel)
    exact (word_filter hd (fun i=>k ≤ axis true i)).symm

def check (χ : Mode) (l : Terms Coeff) (k : ℕ) (t : Cert) : Bool :=
  ready l k && walk t (start (first χ l k false)) (start (first χ l k true))

theorem ordinary (h : check χ l k t) (hj : k≠0 → Vanishes χ l k)
    (hr : 0≤ r) (hr' : r≤1) (hs : 0≤s) (hs' : s≤1) : 0≤ radial χ l r s := by
  simp only [check,Bool.and_eq_true] at h
  have hc := ready_checked h.1
  apply radial_of_ge hc hr hr' hs hs'
  rw [ordinary_trim hc hj hs hs']
  exact le_trans (positive (first_one h.1 χ false).setup (first_one h.1 χ true).setup
    h.2 hr hr' hs hs') (diff_le _ _ _ hr hs)

end

#print axioms Light
#print axioms Setup
#print axioms Light.setup
#print axioms Light.add
#print axioms Setup.good
#print axioms positive
#print axioms positive_two
#print axioms ready
#print axioms first
#print axioms ready_checked
#print axioms first_one
#print axioms check
#print axioms ordinary

end KuramotoCore.Round12.SmallSign
