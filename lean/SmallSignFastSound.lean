import SmallSignFastLeading
import SmallSignFastPass
import SmallSignFastAtlas

namespace KuramotoCore.Round12.SmallSign
namespace Fast
noncomputable section
open Finset

variable {l : Terms Coeff} {q m : Coeff} {r s x y : ℝ} {t u : Cert} {k : ℕ} {χ : Mode}

theorem boost_le : (boost:ℝ)*(scale:ℝ)^2 ≤ (unit:ℝ)^2 := by
  rw [show boost=1532495 by decide +kernel]
  norm_num [scale,unit]

theorem boost_light (h : sqReady q m) (h' : q.box.lo≤10^30) :
    Light (fun p=>boost*sqPos q p) (boost*sqAdd q) ∧
    Light (fun p=>boost*sqNeg q p) (boost*sqSub q) := by
  have hu : pl q≤10^30 := by unfold pl; omega
  have hb : boost=1532495 := by decide +kernel
  obtain ⟨ha,hd⟩ := sq_light h
  refine ⟨⟨?_,by rw [word_smul,ha.2]⟩,⟨?_,by rw [word_smul,hd.2]⟩⟩
  · rw [mass,←mul_sum,hb]
    unfold sqPos
    rw [sum_add_distrib]
    change 1532495*(mass _+mass _)≤_
    rw [marker_mass,marker_mass]
    omega
  · rw [mass,←mul_sum,hb]
    change 1532495*mass (sqNeg q)≤_
    rw [sqNeg,marker_mass]
    omega

theorem boost_bound (h : sqReady q m) (r s : ℝ) :
    diff (fun p=>boost*sqPos q p) (fun p=>boost*sqNeg q p) r s≤
      (unit:ℝ)^2*(r^2*(q.val*(s-m.val)^2)) := by
  obtain ⟨ha,hb⟩ := minor_le h s
  have hd : diff (fun p=>boost*sqPos q p) (fun p=>boost*sqNeg q p) r s=
      (boost:ℝ)*diff (sqPos q) (sqNeg q) r s := by
    simp only [diff,dot,Nat.cast_mul,mul_assoc,mul_sub,mul_sum]
  rw [hd,sq_diff,mul_left_comm,mul_left_comm ((unit:ℝ)^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg boost)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right boost_le ha

theorem ordinary (h : check χ l k t) (hj : k≠0 → Vanishes χ l k)
    (hr : 0≤ r) (hr' : r≤1) (hs : 0≤s) (hs' : s≤1) : 0≤ radial χ l r s := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨hc⟩ := witness h.1
  apply radial_of_ge hc hr hr' hs hs'
  rw [ordinary_trim hc hj hs hs']
  exact le_trans (positive (first_one hc h.1 χ false).setup (first_one hc h.1 χ true).setup
    h.2 hr hr' hs hs') (diff_le _ _ _ hr hs)


theorem critical (h : checkCritical l q m t) (hj : Critical l q m)
    (hr : 0≤ r) (hr' : r≤1) (hs : 0≤s) (hs' : s≤1) : 0≤ radial .forward l r s := by
  simp only [checkCritical,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hc⟩ := witness h.1.1.1
  have ha := first_one hc h.1.1.1 .forward false
  have hb := first_one hc h.1.1.1 .forward true
  obtain ⟨hq,hm⟩ := boost_light h.1.1.2 h.1.2
  have hv := positive_two ha.setup hb.setup (ha.add hq) (hb.add hm) h.2 hr hr' hs hs'
  apply radial_of_ge hc hr hr' hs hs'
  rw [critical_trim hc hj hs hs',mul_add]
  have hd := diff_le .forward hc 3 hr hs
  rcases hv with ht|ht
  · exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
      (minor_le h.1.1.2 s).1)) (ht.trans hd)
  · rw [diff_add] at ht
    rw [add_comm]
    exact ht.trans (add_le_add hd (boost_bound h.1.1.2 r s))

theorem plain (h : check .plain l 0 t) : Nonnegative l :=
  fun _ _ hx hx' hy hy'=>ordinary h (by simp) hx hx' hy hy'

theorem regular (hf : check .forward l k t) (hr : check .reverse l k u)
    (hj : Vanishes .forward l k) (hk : Vanishes .reverse l k) : Nonnegative l :=
  covered (ordinary hf (fun _=>hj)) (ordinary hr (fun _=>hk))

theorem special (hf : checkCritical l q m t) (hr : check .reverse l 2 u)
    (hj : Critical l q m) (hk : Vanishes .reverse l 2) : Nonnegative l :=
  covered (critical hf hj) (ordinary hr (fun _=>hk))


end

#print axioms boost_le
#print axioms boost_light
#print axioms boost_bound
#print axioms ordinary
#print axioms critical
#print axioms plain
#print axioms regular
#print axioms special

end Fast
end KuramotoCore.Round12.SmallSign
