import SmallSignAssembly
import SmallSignMode

namespace KuramotoCore.Round12.SmallSign
open Finset
noncomputable section

def dest (χ : Mode) (p : Cell) : Idx :=
  let i : Fin 41 := ⟨p.1.val+p.2.val,by omega⟩
  match χ with
  | .plain => (⟨p.1.val,by omega⟩,p.2)
  | .forward => (i,p.2)
  | .reverse => (i,p.1)

def baseX : Mode → ℕ
  | .reverse => B^42
  | _ => B

def baseY : Mode → ℕ
  | .plain => B^41
  | .forward => B^42
  | .reverse => B

def moveCell {R : Type} [CommSemiring R] (χ : Mode) (a : Cell→R) (z : Idx) :=
  ∑p,if dest χ p=z then a p else 0

def grid (χ : Mode) (neg : Bool) (l : Terms Coeff) : Mat :=
  moveCell χ (packedCoeff neg l)

def coeffs (χ : Mode) (l : Terms Coeff) := moveCell χ (actual l)

def value (a : Idx→ℝ) (r s : ℝ) :=
  ∑z,a z*(r^z.1.val*s^z.2.val)

variable {l : Terms Coeff} {r s : ℝ}

theorem moveCell_sum {R : Type} [CommSemiring R] (χ : Mode) (a : Cell→R) (b : Idx→R) :
    ∑z,moveCell χ a z*b z=∑p,a p*b (dest χ p) := by
  simp only [moveCell,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem grid_mass (χ : Mode) (h : checked l) (neg : Bool) :
    mass (grid χ neg l)=feature neg 1 1 l := by
  rw [feature_eq h]
  simpa only [mass,grid,one_pow,mul_one] using moveCell_sum χ (packedCoeff neg l) (fun _=>1)

theorem grid_word (χ : Mode) (h : checked l) (neg : Bool) :
    word (grid χ neg l)=feature neg (baseX χ) (baseY χ) l := by
  rw [feature_eq h]
  change (∑z,moveCell χ (packedCoeff neg l) z*B^(code z).val)=_
  rw [moveCell_sum]
  apply sum_congr rfl
  intro p _
  rw [code_val,mul_assoc]
  apply congrArg (fun n=>packedCoeff neg l p*n)
  cases χ <;> dsimp only [dest,baseX,baseY] <;> generalize B=b
  · rw [pow_add,pow_mul]
  · rw [←pow_mul,←pow_add]
    apply congrArg (fun n=>b^n)
    omega
  · rw [←pow_mul,←pow_add]
    apply congrArg (fun n=>b^n)
    omega

theorem coeffs_eval (χ : Mode) (h : checked l) (hr : 0≤r) (hr' : r≤1)
    (hs : 0≤s) (hs' : s≤1) :
    value (coeffs χ l) r s=total (χ.X r s)*total (χ.Y r s)*radial χ l r s := by
  obtain ⟨hx,hx',hy,hy'⟩ := χ.bounds hr hr' hs hs'
  rw [radial,actual_eq h hx hx' hy hy',value,coeffs,moveCell_sum]
  apply sum_congr rfl
  intro p _
  cases χ <;> simp only [dest,Mode.X,Mode.Y,pow_add,mul_pow] <;> ring

theorem coeffs_le (χ : Mode) (l : Terms Coeff) (p : Idx) :
    (grid χ false l p:ℝ)-grid χ true l p≤(scale:ℝ)^2*coeffs χ l p := by
  simp only [grid,coeffs,moveCell,Nat.cast_sum,←sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases h : dest χ i=p
  · simpa only [h,if_true] using packedCoeff_le l i
  · simp [h]

end

#print axioms dest
#print axioms baseX
#print axioms baseY
#print axioms moveCell
#print axioms grid
#print axioms coeffs
#print axioms value
#print axioms moveCell_sum
#print axioms grid_mass
#print axioms grid_word
#print axioms coeffs_eval
#print axioms coeffs_le

end KuramotoCore.Round12.SmallSign
