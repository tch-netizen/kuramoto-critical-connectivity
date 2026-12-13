import SmallSignFastWitness

namespace KuramotoCore.Round12.SmallSign
namespace Fast
open Finset
noncomputable section

variable {l : Terms Coeff} {r s : ℝ} {k : ℕ}

def grid (χ : Mode) (neg : Bool) (w : Witness l) : Mat := moveCell χ (w.Z neg)

def coeffs (χ : Mode) (w : Witness l) := moveCell χ w.R

theorem grid_mass (χ : Mode) (w : Witness l) (neg : Bool) :
    mass (grid χ neg w)≤sized l := by
  have h : mass (grid χ neg w)=∑ i,w.Z neg i := by
    simpa only [mass,grid,mul_one] using moveCell_sum χ (w.Z neg) (fun _=>1)
  exact h.trans_le (w.cost neg)

theorem grid_word (χ : Mode) (w : Witness l) (neg : Bool) :
    word (grid χ neg w)=feature neg (baseX χ) (baseY χ) l := by
  rw [w.digits]
  change (∑z,moveCell χ (w.Z neg) z*B^(code z).val)=_
  rw [moveCell_sum]
  apply sum_congr rfl
  intro p _
  rw [code_val,mul_assoc]
  apply congrArg (fun n=>w.Z neg p*n)
  cases χ <;> dsimp only [dest,baseX,baseY] <;> generalize B=b
  · rw [pow_add,pow_mul]
  · rw [←pow_mul,←pow_add]
    apply congrArg (fun n=>b^n)
    omega
  · rw [←pow_mul,←pow_add]
    apply congrArg (fun n=>b^n)
    omega

theorem coeffs_eval (χ : Mode) (w : Witness l) (hr : 0≤r) (hr' : r≤1)
    (hs : 0≤s) (hs' : s≤1) :
    value (coeffs χ w) r s=total (χ.X r s)*total (χ.Y r s)*radial χ l r s := by
  obtain ⟨hx,hx',hy,hy'⟩ := χ.bounds hr hr' hs hs'
  rw [radial,w.real _ _ hx hx' hy hy',value,coeffs,moveCell_sum]
  apply sum_congr rfl
  intro p _
  cases χ <;> simp only [dest,Mode.X,Mode.Y,pow_add,mul_pow] <;> ring

theorem coeffs_le (χ : Mode) (w : Witness l) (p : Idx) :
    (grid χ false w p:ℝ)-grid χ true w p≤(unit:ℝ)^2*coeffs χ w p := by
  simp only [grid,coeffs,moveCell,Nat.cast_sum,←sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases h : dest χ i=p
  · simpa only [h,if_true] using w.est i
  · simp [h]


theorem first_one (w : Witness l) (h : ready l k) (χ : Mode) (neg : Bool) :
    Light (trimmed k (grid χ neg w)) (first χ l k neg) := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at h
  have hu : mass (grid χ neg w)≤2^254 := by
    exact (grid_mass χ w neg).trans h.2
  constructor
  · apply le_trans _ hu
    apply sum_le_sum
    intro i _
    unfold trimmed
    split <;> simp
  · rw [first,←grid_word χ w,←word_suffix true k h.1.2]
    have hd (i : Idx) : grid χ neg w i<B :=
      lt_of_le_of_lt ((mass_le _ i).trans hu) (by decide +kernel)
    exact (word_filter hd (fun i=>k ≤ axis true i)).symm



end

#print axioms grid
#print axioms coeffs
#print axioms grid_mass
#print axioms grid_word
#print axioms coeffs_eval
#print axioms coeffs_le
#print axioms first_one

end Fast
end KuramotoCore.Round12.SmallSign
