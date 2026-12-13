import SmallSignFastBand

namespace KuramotoCore.Round12.SmallSign.Fast
noncomputable section

private theorem real_scale : 0<(scale:ℝ) := by exact_mod_cast scale_pos

private theorem real_toNat (z : ℤ) : (z.toNat:ℝ)=max (z:ℝ) 0 := by
  have h : (z.toNat:ℤ)=max z 0 := by omega
  rw [←Int.cast_natCast,h,Int.cast_max,Int.cast_zero]

private theorem max_scale (x : ℝ) :
    max (x*(scale:ℝ)) 0=max x 0*(scale:ℝ) := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,max_eq_right (mul_nonpos_of_nonpos_of_nonneg h real_scale.le),zero_mul]
  · rw [max_eq_left h,max_eq_left (mul_nonneg h real_scale.le)]

private theorem ceil_mul (n d : ℕ) (hd : 0<d) :
    n≤((n+(d-1))/d)*d := by
  let v := n+(d-1)
  have h : v<(v/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  rw [Nat.add_mul,one_mul] at h
  change n≤(v/d)*d
  omega

private theorem dLo_fit {z : ℤ} {x : ℝ} (h : (z:ℝ)≤x*scale) :
    (dLo z.toNat:ℝ)≤unit*max x 0 := by
  have hh : (dLo z.toNat:ℝ)*scale.toNat≤(z.toNat:ℝ)*unit := by
    exact_mod_cast Nat.div_mul_le_self (z.toNat*unit) scale.toNat
  rw [real_toNat scale,max_eq_left real_scale.le,real_toNat] at hh
  apply le_of_mul_le_mul_right _ real_scale
  have hb := max_le_max h (le_refl (0:ℝ))
  rw [max_scale] at hb
  exact hh.trans ((mul_le_mul_of_nonneg_right hb unit_pos_real.le).trans_eq (by ring))

private theorem dHi_fit {z : ℤ} {x : ℝ} (h : x*scale≤(z:ℝ)) :
    unit*max x 0≤(dHi z.toNat:ℝ) := by
  have hh : (z.toNat:ℝ)*unit≤(dHi z.toNat:ℝ)*scale.toNat := by
    exact_mod_cast ceil_mul (z.toNat*unit) scale.toNat (by decide +kernel)
  rw [real_toNat scale,max_eq_left real_scale.le,real_toNat] at hh
  apply le_of_mul_le_mul_right _ real_scale
  have hb := max_le_max h (le_refl (0:ℝ))
  rw [max_scale] at hb
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right hb unit_pos_real.le).trans hh)

def sPos (a : Coeff) : Band :=
  Band.single 0 (dLo (pl a)) (dHi (ph a)) (max a.val 0)
    (dLo_fit a.fit.1) (dHi_fit a.fit.2)

def sNeg (a : Coeff) : Band :=
  Band.single 0 (dLo (nl a)) (dHi (nh a)) (max (-a.val) 0)
    (dLo_fit a.fit.neg.1) (dHi_fit a.fit.neg.2)

theorem scalar_ev (a : Coeff) (x : ℝ) : (sPos a).ev x-(sNeg a).ev x=a.val := by
  simp only [sPos,sNeg,Band.single_ev,Fin.val_zero,pow_zero,mul_one]
  rcases le_total 0 a.val with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

end

#print axioms sPos
#print axioms sNeg
#print axioms scalar_ev

end KuramotoCore.Round12.SmallSign.Fast
