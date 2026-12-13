import SmallModelCaps

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc SmallSign

open Model (b1 sign tau tau_range)

namespace Curve

def Funds (z : Curve) (b : Bounds) :=
  ∀i s, 0≤(z.add1 i s).box.lo ∧ 0≤(z.add3 i s).box.lo ∧
  ∀u, 0≤(z.eta0 i s u).box.lo ∧ 0≤(z.eta1 i s u).box.lo ∧
    0≤(11-(z.eta0 i s u+z.eta1 i s u+z.add1 i s*b.i1+z.add3 i s*b.i3)).box.lo

instance (z : Curve) (b : Bounds) : Decidable (z.Funds b) := by unfold Funds; infer_instance

theorem b1_pos {v : Fin 2 → Coeff} {t : ℝ} (h : ∀i,0≤(v i).box.lo)
    (ht : 0≤t ∧ t≤1) : 0≤b1 v t :=
  add_nonneg (mul_nonneg (coeff_nonneg (h 0)) (sub_nonneg.mpr ht.2))
    (mul_nonneg (coeff_nonneg (h 1)) ht.1)

variable {z : Curve} {b : Bounds} {m : Four}

theorem funds_le (h : z.Funds b) (i : Fin 4) (s : Bool) {t : ℝ} (ht : 0≤t ∧ t≤1) :
    b1 (z.eta0 i s) t+b1 (z.eta1 i s) t+(z.add1 i s).val*b.i1.val+
      (z.add3 i s).val*b.i3.val≤11 := by
  have hh (u : Fin 2) :
      (z.eta0 i s u).val+(z.eta1 i s u).val+(z.add1 i s).val*b.i1.val+
      (z.add3 i s).val*b.i3.val≤11 := by
    simpa [sub_nonneg] using coeff_nonneg ((h i s).2.2 u).2.2
  unfold b1
  linarith only [mul_le_mul_of_nonneg_right (hh 0) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_right (hh 1) ht.1]

theorem cap_eq (z : Curve) (b : Bounds) (i k : Fin 4) (s : Bool) (t : ℝ) :
    b1 (z.cap b i s k) t=b1 (z.eta0 i s) t*(b.x0 k).val+b1 (z.eta1 i s) t*(b.x1 k).val+
      (z.add1 i s).val*(b.y1 k).val+(z.add3 i s).val*(b.y3 k).val := by
  simp only [b1,cap,Coeff.val_add,Coeff.val_mul]
  ring

theorem div_fee {x y u p : ℝ} (hp : 0<p) (hu : 0≤u) (h : x≤y*p) :
    u/p*x≤u*y := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_assoc]
  exact mul_le_mul_of_nonneg_left h hu

theorem rates_valid (f : Frame) (v : SchurData) (h : z.Funds b) (hm : b.Holds m) :
    ((packModel f v z b).trial.prices ((packModel f v z b).tariff.rates m)).Valid m := by
  let a := packModel f v z b
  have ha (U : Point) (hu : U.Valid) : 0≤a.tariff.eta0 U ∧ 0≤a.tariff.eta1 U ∧
      0≤a.tariff.add1 U ∧ 0≤a.tariff.add3 U := by
    obtain ⟨hp,hq,hx⟩ := h U.i (sign U)
    exact ⟨b1_pos (fun u=>(hx u).1) (tau_range hu),
      b1_pos (fun u=>(hx u).2.1) (tau_range hu),coeff_nonneg hp,coeff_nonneg hq⟩
  constructor
  · intro U hu i e
    obtain ⟨h0,h1,h2,h3⟩ := ha U hu
    have hp := hm.p1
    have hq := hm.p3
    change 0≤a.tariff.rates m U i e
    have mk (i j : Fin 4) : 0 ≤ mark i j := by unfold mark; split <;> norm_num
    have hx (x : ℝ) (j k : Fin 4) (hx : 0≤x) : 0≤x*mark i j*mark e k :=
      mul_nonneg (mul_nonneg hx (mk _ _)) (mk _ _)
    exact add_nonneg (add_nonneg (add_nonneg (hx _ _ _ h0) (hx _ _ _ h1))
      (hx _ _ _ (div_nonneg h2 hp.le))) (hx _ _ _ (div_nonneg h3 hq.le))
  · intro U hu
    obtain ⟨_,_,h2,h3⟩ := ha U hu
    change amount (a.tariff.rates m U)≤11
    rw [Tariff.amount_rates]
    have h2' := div_fee hm.p1 h2 hm.inv1
    have h3' := div_fee hm.p3 h3 hm.inv3
    rw [mul_one] at h2' h3'
    exact (add_le_add (add_le_add le_rfl h2') h3').trans (funds_le h U.i (sign U) (tau_range hu))
  · intro U hu k
    obtain ⟨h0,h1,h2,h3⟩ := ha U hu
    change weigh (a.tariff.rates m U) _≤b1 (z.cap b U.i (sign U) k) (tau |U.z|)
    rw [Tariff.weigh_rates,cap_eq]
    exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hm.step0 k) h0)
      (mul_le_mul_of_nonneg_left (hm.step1 k) h1)) (div_fee hm.p1 h2 (hm.jump1 k)))
      (div_fee hm.p3 h3 (hm.jump3 k))

end Curve

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Curve.funds_le
#print axioms KuramotoCore.Round12.SmallArc.Curve.rates_valid
