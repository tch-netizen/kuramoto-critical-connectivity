import QuarterOperatorBounds

open scoped BigOperators

noncomputable section

namespace KuramotoCore.QuarterRepair

theorem finite_transport_exists {n : ℕ} (a b : Fin n → ℝ)
    (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i) (hsum : (∑ i,a i)=(∑ i,b i)) :
    ∃ T : Fin n → Fin n → ℝ,(∀ i j,0≤T i j) ∧
      (∀ i,(∑ j,T i j)=a i) ∧ (∀ j,(∑ i,T i j)=b j) := by
  by_cases hz : (∑ i,a i)=0
  · have ha0 : ∀ i,a i=0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ha j)).mp hz i (Finset.mem_univ i)
    have hb0 : ∀ i,b i=0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hb j)).mp (hsum.symm.trans hz) i (Finset.mem_univ i)
    refine ⟨fun _ _ => 0,fun _ _ => le_rfl,?_,?_⟩
    · intro i; simp [ha0 i]
    · intro j; simp [hb0 j]
  · have hpos : 0<(∑ i,a i) := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => ha i)) (Ne.symm hz)
    refine ⟨fun i j => a i*b j/(∑ k,a k),?_,?_,?_⟩
    · intro i j
      exact div_nonneg (mul_nonneg (ha i) (hb j)) hpos.le
    · intro i
      rw [← Finset.sum_div,← Finset.mul_sum,← hsum]
      field_simp
    · intro j
      rw [← Finset.sum_div,← Finset.sum_mul]
      field_simp

theorem error_transport_exists {n : ℕ} (e : Fin n → ℝ) (he : (∑ j,e j)=0) :
    ∃ T : Fin n → Fin n → ℝ,(∀ j k,0≤T j k) ∧
      (∀ j,(∑ k,T j k)-(∑ k,T k j)=e j) ∧
      (∀ j,(∑ k,T j k)+(∑ k,T k j)=|e j|) := by
  have hp (x : ℝ) : max x 0-max (-x) 0=x ∧ max x 0+max (-x) 0=|x| := by
    by_cases hx : 0≤x
    · rw [max_eq_left hx,max_eq_right (by linarith),abs_of_nonneg hx]
      constructor <;> ring
    · have hx' : x≤0 := le_of_not_ge hx
      rw [max_eq_right hx',max_eq_left (by linarith),abs_of_nonpos hx']
      constructor <;> ring
  have hb : (∑ j,max (e j) 0)=(∑ j,max (-e j) 0) := by
    have hh : (∑ j,max (e j) 0)-(∑ j,max (-e j) 0)=0 := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [(hp _).1]
      exact he
    linarith only [hh]
  obtain ⟨T,hT,hr,hc⟩ := finite_transport_exists (fun j => max (e j) 0)
    (fun j => max (-e j) 0) (fun j => le_max_right _ _) (fun j => le_max_right _ _) hb
  refine ⟨T,hT,?_,?_⟩
  · intro j
    rw [hr,hc]
    exact (hp _).1
  · intro j
    rw [hr,hc]
    exact (hp _).2

def transportCorrection {m n : ℕ} (R : Fin m → Fin n → Fin n → ℝ)
    (T : Fin n → Fin n → ℝ) (i : Fin m) (j : Fin n) : ℝ :=
  (∑ k,R i k j*T k j)-(∑ k,R i j k*T j k)

theorem transportCorrection_row_zero {m n : ℕ} (R : Fin m → Fin n → Fin n → ℝ)
    (T : Fin n → Fin n → ℝ) (i : Fin m) : (∑ j,transportCorrection R T i j)=0 := by
  unfold transportCorrection
  rw [Finset.sum_sub_distrib,Finset.sum_comm (f:=fun j k => R i k j*T k j)]
  ring

theorem transportCorrection_column {m n : ℕ} (R : Fin m → Fin n → Fin n → ℝ)
    (T : Fin n → Fin n → ℝ) (hR : ∀ j k,(∑ i,R i j k)=1) (j : Fin n) :
    (∑ i,transportCorrection R T i j)=(∑ k,T k j)-(∑ k,T j k) := by
  unfold transportCorrection
  rw [Finset.sum_sub_distrib,Finset.sum_comm (f:=fun i k => R i k j*T k j),
    Finset.sum_comm (f:=fun i k => R i j k*T j k)]
  simp only [← Finset.sum_mul,hR,one_mul]

theorem transportCorrection_abs_bound {m n : ℕ} (R : Fin m → Fin n → Fin n → ℝ)
    (T : Fin n → Fin n → ℝ) (W : Fin m → Fin n → ℝ) (H : ℝ)
    (hH : 0<H) (hW : ∀ i j,0≤W i j) (hR0 : ∀ i j k,0≤R i j k)
    (hRleft : ∀ i j k,R i j k≤W i j/H)
    (hRright : ∀ i j k,R i j k≤W i k/H) (hT : ∀ j k,0≤T j k)
    (i : Fin m) (j : Fin n) :
    |transportCorrection R T i j|≤(W i j/H)*((∑ k,T j k)+(∑ k,T k j)) := by
  have hin0 : 0≤∑ k,R i k j*T k j :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hR0 i k j) (hT k j))
  have hout0 : 0≤∑ k,R i j k*T j k :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hR0 i j k) (hT j k))
  have hin : (∑ k,R i k j*T k j)≤(W i j/H)*(∑ k,T k j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hRright i k j) (hT k j))
  have hout : (∑ k,R i j k*T j k)≤(W i j/H)*(∑ k,T j k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hRleft i j k) (hT j k))
  have hp := div_nonneg (hW i j) hH.le
  have hTin : 0≤(W i j/H)*(∑ k,T k j) :=
    mul_nonneg hp (Finset.sum_nonneg (fun k _ => hT k j))
  have hTout : 0≤(W i j/H)*(∑ k,T j k) :=
    mul_nonneg hp (Finset.sum_nonneg (fun k _ => hT j k))
  unfold transportCorrection
  apply abs_le.mpr
  constructor <;> nlinarith only [hin0,hout0,hin,hout,hTin,hTout]

end KuramotoCore.QuarterRepair

end

#print axioms KuramotoCore.QuarterRepair.error_transport_exists
#print axioms KuramotoCore.QuarterRepair.transportCorrection_abs_bound
