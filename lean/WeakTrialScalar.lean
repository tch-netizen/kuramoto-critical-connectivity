import WeakResponseTransfer
import WeakTransferCoupling

open scoped BigOperators
namespace KuramotoCore.QuarterRepair
open Round12.TinyTrial QuarterKernel Round12.PhysicalDual Round12.WeakStray

theorem bounded_profile_energy {n : ℕ} (B : Finset (Fin n)) (j : Fin n→Fin 4) (u : Phase n)
    (hsize : ∀l,0<(group B j l).card) (r : Fin 4→ℝ) (hr : ∀i,|r i|≤4) :
    retainedCliqueEnergy B j (quarterProfileTest B j u r)≤16*retainedCliqueEnergy B j u := by
  rw [quarterProfileTest_energy B j u r hsize,quarterProfile_energy B j u hsize,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  have hh : (r l)^2≤16 := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) (hr l) 2
    norm_num at ht
    exact ht
  rw [mul_comm 16]
  exact mul_le_mul_of_nonneg_left hh (mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

theorem bounded_profile_transfer (E H X Y A C Q R ε τ : ℝ)
    (hE : 0≤E) (hY : 0≤Y)
    (hε : 0≤ε) (hτ : 0≤τ) (hquad : ε≤τ^2/100000000000) (hlinear : ε≤τ/1000000)
    (hx : X≤2048*E) (hy : Y≤16*H) (hh : H≤16*E)
    (hs : Q≤E+20*ε*X) (hv : R≤H+8*ε*Y)
    (hc : (A-C)^2≤1000*ε*X*Y) :
    Q+2*A+R≤E+2*C+H+τ*E := by
  have hy' : Y≤256*E := by linarith only [hy,hh]
  have hxy := mul_le_mul hx hy' hY (show 0≤2048*E by positivity)
  have hc' := mul_le_mul_of_nonneg_left hxy hε
  have ht := mul_le_mul_of_nonneg_right hquad (sq_nonneg E)
  have hdiff : (A-C)^2≤(τ*E/4)^2 := by
    nlinarith only [hc,hc',ht,mul_nonneg (sq_nonneg τ) (sq_nonneg E)]
  have ha : A-C≤τ*E/4 := by nlinarith only [hdiff,mul_nonneg hτ hE]
  have hl := mul_le_mul_of_nonneg_right hlinear hE
  have h1 := mul_le_mul_of_nonneg_left hx hε
  have h2 := mul_le_mul_of_nonneg_left hy' hε
  linarith only [hs,hv,ha,hl,h1,h2,mul_nonneg hτ hE]

theorem weighted_profile_transfer (a b P Q R S τ E : ℝ)
    (ha : 1/4≤a ∧ a≤1) (hb : 1/4≤b ∧ b≤1) (hτ : 0≤τ) (hE : 0≤E)
    (h : 0≤a*P+b*Q) (hp : P≤R+τ*E) (hq : Q≤S+τ*E) :
    -(2*τ)*E≤a*R+b*S := by
  have hm := mul_le_mul_of_nonneg_left hp (show 0≤a by linarith only [ha.1])
  have hn := mul_le_mul_of_nonneg_left hq (show 0≤b by linarith only [hb.1])
  have hj := mul_le_mul_of_nonneg_right (add_le_add ha.2 hb.2) (mul_nonneg hτ hE)
  linarith only [h,hm,hn,hj]

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.bounded_profile_transfer
