import GaugeQuarticCertificate
import QuarticBounds60
import FarGlobalGauge
import PhaseSymmetries

namespace KuramotoCore.Round12.Quartic.Gauge

variable {n : ℕ}

theorem power_rotate (θ : Phase n) (c : ℝ) (k : ℤ) :
    power (PhaseSymmetries.rotate θ c) k=power θ k := by
  rw [←power_cos,←power_cos]
  refine av_congr fun x=>av_congr fun y=>congrArg Real.cos ?_
  unfold PhaseSymmetries.rotate
  ring

theorem align_phase (hn : 0<n) (θ : Phase n) :
    ∃ c : ℝ, Aligned (PhaseSymmetries.rotate θ c) ∧
      0≤fourthMean (PhaseSymmetries.rotate θ c) ∧
      Real.sqrt (orderNormSq (fun x=>4*θ x))=
        fourthMean (PhaseSymmetries.rotate θ c)*(n:ℝ) := by
  obtain ⟨α,R,hR⟩ := FarGlobal.exists_gauge hn θ
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  let ψ := PhaseSymmetries.rotate θ (-α)
  have hm : fourthMean ψ=R := by
    simp only [ψ,PhaseSymmetries.rotate,←sub_eq_add_neg,fourthMean,av,hR.real]
    field_simp
  have hp : power ψ 4=R^2 := by
    rw [power_rotate]
    simp only [power_order,Int.cast_ofNat,hR.norm]
    field_simp
  have hs : Aligned ψ := by
    simp only [power,Int.cast_ofNat] at hp
    unfold fourthMean at hm
    rw [hm] at hp
    unfold Aligned
    nlinarith only [hp]
  refine ⟨-α,hs,hR.lo.trans hm.ge,?_⟩
  rw [hR.norm,←mul_pow,Real.sqrt_sq (mul_nonneg hn'.le hR.lo),hm,mul_comm]

def Excluded (b : Window) : Prop :=
  ∀(n : ℕ),0<n → ∀ (G : Graph n) (θ : Phase n),b.Holds θ → IsLocalMinimum G θ →
    (∀x,0≤av (degreeWeight G x)) → False

theorem Safe.excluded {b : Window} {l : KeyForm} (hl : Safe b l)
    (hc : checkKeys b.firstHi 2284 10000 l=true) (hi : 0<b.firstHi) :
    Excluded b := fun _ hn G _ hb h hd=>hl.exclusion hc hi hn G hb h hd

def Covers (b : Window) (x y : ℝ) : Prop :=
  b.firstLo≤x ∧ x≤b.firstHi ∧ b.fourthLo≤y ∧ y≤b.fourthHi

theorem window_of_cover (b : Window) {θ : Phase n} (ha : Aligned θ)
    (h1 : 0≤b.firstLo) (h4 : 0≤b.fourthLo)
    (h2 : power θ 2≤(2284/10000:ℝ)^2)
    (hc : Covers b (10000*Real.sqrt (power θ 1)) (10000*fourthMean θ)) :
    b.Holds θ := by
  obtain ⟨l,r,s,t⟩ := hc
  have hx : 0≤(b.firstLo:ℝ) := by exact_mod_cast h1
  have hy : 0≤(b.fourthLo:ℝ) := by exact_mod_cast h4
  refine ⟨ha,?_,?_,s,t⟩
  · intro j
    cases j <;> simp only [Band.lo,Band.freq,Int.cast_zero]
    · simpa only [mul_pow,Real.sq_sqrt (power_nonneg θ 1)] using pow_le_pow_left₀ hx l 2
    · exact (by norm_num : (0:ℝ)^2≤0).trans (mul_nonneg (sq_nonneg _) (power_nonneg _ _))
    · rw [fourthMean_square ha,←mul_pow]
      exact pow_le_pow_left₀ hy s 2
  · intro j
    cases j <;> simp only [Band.hi,Band.freq,Int.cast_ofNat]
    · simpa only [mul_pow,Real.sq_sqrt (power_nonneg θ 1)] using
        pow_le_pow_left₀ (hx.trans l) r 2
    · linarith only [h2]
    · rw [fourthMean_square ha,←mul_pow]
      exact pow_le_pow_left₀ (hy.trans s) t 2

theorem exclusion_cover (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (hd : (6929/10000:ℝ)*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (a b : ℝ)
    (hlo : a*(n:ℝ)≤Real.sqrt (orderNormSq (fun x=>4*θ x)))
    (hc : ∀ x y : ℝ,0≤x → x≤1150 → 10000*a≤y → y≤10000*b →
      ∃w : Window,Excluded w ∧ 0≤w.firstLo ∧ 0≤w.fourthLo ∧ Covers w x y) :
    b*(n:ℝ)<Real.sqrt (orderNormSq (fun x=>4*θ x)) := by
  classical
  by_contra! hhi
  obtain ⟨c,ha,_,hm⟩ := align_phase hn θ
  let ψ := PhaseSymmetries.rotate θ c
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have h1 := (Transport.localMinimum_first_cap hn G hd h hns).le
  have h2 := Quadrupole.localMinimum_second_cap hn G h hns (6929/10000) (by norm_num) hd
  have hp : power ψ 1≤(23/200:ℝ)^2 := by
    rw [power_rotate]
    exact R60.power_of_sqrt_bound hn θ 1 (23/200) (by simpa using h1)
  have hq : power ψ 2≤(2284/10000:ℝ)^2 := by
    rw [power_rotate]
    apply R60.power_of_sqrt_bound hn θ 2
    simp only [secondNorm] at h2
    push_cast
    linarith only [h2]
  have hu : 10000*Real.sqrt (power ψ 1)≤1150 := by
    have hh := Real.sqrt_le_sqrt hp
    rw [Real.sqrt_sq (by norm_num : (0:ℝ)≤23/200)] at hh
    linarith only [hh]
  rw [hm] at hlo hhi
  obtain ⟨w,he,hx,hy,hcover⟩ := hc _ (10000*fourthMean ψ) (by positivity) hu
    (mul_le_mul_of_nonneg_left ((mul_le_mul_right hn').mp hlo) (by norm_num))
    (mul_le_mul_of_nonneg_left ((mul_le_mul_right hn').mp hhi) (by norm_num))
  apply he n hn G ψ (window_of_cover w ha hx hy hq hcover)
    ((PhaseSymmetries.localMinimum_rotate_iff G θ c).mpr h)
  refine row_density hn G _ ?_
  intro i
  have hm' : minimumDegree G≤G.degree i := G.minDegree_le_degree i
  exact hd.trans (add_le_add_right (by exact_mod_cast hm' : (minimumDegree G:ℝ)≤(G.degree i:ℝ)) 1)

end KuramotoCore.Round12.Quartic.Gauge

#print axioms KuramotoCore.Round12.Quartic.Gauge.align_phase
#print axioms KuramotoCore.Round12.Quartic.Gauge.Safe.excluded
#print axioms KuramotoCore.Round12.Quartic.Gauge.exclusion_cover
