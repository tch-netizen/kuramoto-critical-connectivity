import GaugeFastRep

namespace KuramotoCore.Round12.Quartic.Gauge.Fast.Wide.Rep

theorem vanish {m z : ℤ} {f : Functional} (hf : Rep m z f) (hm : m<radix) (hz : z=0) :
    ∀ v, f v=0 := by
  induction hf with
  | zero => exact fun _ => rfl
  | @cons m h a y f ha hp ih =>
    have hrad := (add_nonneg (abs_nonneg _) hp.nonneg).trans ha |>.trans_lt hm
    have hy : y=0 := by
      by_contra h
      have h1 : 1 ≤ |y| := by have := abs_pos.mpr h; omega
      have h2 : radix ≤ |a| := by
        rw [show a=-(radix*y) by linarith only [hz],abs_neg,abs_mul,abs_of_pos hrad]
        exact le_mul_of_one_le_right hrad.le h1
      linarith only [h2,hm,hp.nonneg,ha]
    have he : a=0 := by simpa only [hy,mul_zero,add_zero] using hz
    have ht : h<radix := by linarith only [ha,hm,abs_nonneg a]
    intro v
    simp only [he,Int.cast_zero,zero_mul,zero_add,ih ht hy]

theorem injective {m h z w : ℤ} {f g : Functional} (hf : Rep m z f) (hg : Rep h w g)
    (hm : m+h<radix) (he : z=w) : ∀ v, f v=g v := by
  have h1 := hf.add (hg.smul (-1))
  have hk : m + |(-1:ℤ)| * h < radix := by simpa using hm
  have hz : z+(-1)*w=0 := by rw [he]; ring
  intro v
  have ht := h1.vanish hk hz v
  push_cast at ht
  linarith only [ht]

end KuramotoCore.Round12.Quartic.Gauge.Fast.Wide.Rep

#print axioms KuramotoCore.Round12.Quartic.Gauge.Fast.Wide.Rep.injective
