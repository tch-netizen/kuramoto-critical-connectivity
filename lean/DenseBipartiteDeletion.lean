import WeightedOverlapRepair

open scoped BigOperators

noncomputable section

namespace KuramotoCore.QuarterRepair

/-- Exact finite weighted deletion with prescribed small marginal corrections.
The common baseline deletion is 8εW. Only an additional ε times opposite-side
cardinality is requested at each endpoint. The output deletes at most16ε of
every original weight and preserves its support. -/
theorem dense_bipartite_deletion {m n : ℕ} (hm : 0<m) (hn : 0<n)
    (W : Fin m → Fin n → ℝ) (ε : ℝ) (hε : 0≤ε) (hsmall : 16*ε≤1)
    (hW0 : ∀ i j,0≤W i j) (hW1 : ∀ i j,W i j≤1)
    (hrow : ∀ i,(5/8 : ℝ)*(n : ℝ)≤∑ j,W i j)
    (hcol : ∀ j,(5/8 : ℝ)*(m : ℝ)≤∑ i,W i j)
    (r : Fin m → ℝ) (c : Fin n → ℝ)
    (hr : ∀ i,0≤r i ∧ r i≤ε*(n : ℝ))
    (hc : ∀ j,0≤c j ∧ c j≤ε*(m : ℝ))
    (hbalance : (∑ i,r i)=(∑ j,c j)) :
    ∃ Z : Fin m → Fin n → ℝ,
      (∀ i j,0≤Z i j ∧ Z i j≤16*ε*W i j ∧ Z i j≤W i j) ∧
      (∀ i,(∑ j,Z i j)=8*ε*(∑ j,W i j)+r i) ∧
      (∀ j,(∑ i,Z i j)=8*ε*(∑ i,W i j)+c j) := by
  have hmR : (0 : ℝ)<m := by exact_mod_cast hm
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  let d : Fin m → ℝ := fun i => ∑ j,W i j
  have hd : ∀ i,0<d i := fun i => lt_of_lt_of_le (by positivity) (hrow i)
  let a : Fin m → ℝ := fun i => r i/d i
  have ha (i : Fin m) : 0≤a i ∧ a i≤(8/5 : ℝ)*ε := by
    refine ⟨div_nonneg (hr i).1 (hd i).le,?_⟩
    apply (div_le_iff₀ (hd i)).mpr
    have hh := mul_le_mul_of_nonneg_left (hrow i) (show 0≤(8/5 : ℝ)*ε by positivity)
    dsimp only [d]
    nlinarith only [hh,(hr i).2]
  let B : Fin m → Fin n → ℝ := fun i j => (8*ε+a i)*W i j
  let e : Fin n → ℝ := fun j => (∑ i,a i*W i j)-c j
  have hrowB (i : Fin m) : (∑ j,B i j)=8*ε*d i+r i := by
    dsimp only [B]
    rw [← Finset.mul_sum]
    change (8*ε+r i/d i)*d i=8*ε*d i+r i
    rw [add_mul,div_mul_cancel₀ _ (hd i).ne']
  have hea : (∑ j,e j)=0 := by
    dsimp only [e]
    rw [Finset.sum_sub_distrib,Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have hp (i : Fin m) : a i*(∑ j,W i j)=r i := by
      change (r i/d i)*d i=r i
      exact div_mul_cancel₀ _ (hd i).ne'
    simp_rw [hp]
    rw [hbalance]
    ring
  have heb (j : Fin n) : |e j|≤(8/5 : ℝ)*ε*(m : ℝ) := by
    have h0 : 0≤∑ i,a i*W i j := Finset.sum_nonneg (fun i _ => mul_nonneg (ha i).1 (hW0 i j))
    have hu : (∑ i,a i*W i j)≤(8/5 : ℝ)*ε*(m : ℝ) := by
      calc
        _ ≤ ∑ i,(8/5 : ℝ)*ε*W i j :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (ha i).2 (hW0 i j))
        _ ≤ ∑ _i : Fin m,(8/5 : ℝ)*ε := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_of_le_one_right (by positivity) (hW1 i j)
        _ = _ := by simp; ring
    dsimp only [e]
    apply abs_le.mpr
    have hεm : 0≤ε*(m : ℝ) := mul_nonneg hε hmR.le
    constructor <;> linarith only [h0,hu,(hc j).1,(hc j).2,hεm]
  obtain ⟨Δ,hΔrow,hΔcol,hΔbound⟩ := column_repair_five_eighths hm W hW0 hW1 hcol e hea
  have hΔ (i : Fin m) (j : Fin n) : |Δ i j|≤(32/5 : ℝ)*ε*W i j := by
    have hp : 0≤4*W i j/(m : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (hW0 i j)) hmR.le
    have hh := mul_le_mul_of_nonneg_left (heb j) hp
    have hid : (4*W i j/(m : ℝ))*((8/5 : ℝ)*ε*(m : ℝ))=(32/5 : ℝ)*ε*W i j := by
      field_simp
      ring
    rw [hid] at hh
    exact (hΔbound i j).trans hh
  refine ⟨fun i j => B i j+Δ i j,?_,?_,?_⟩
  · intro i j
    change 0≤B i j+Δ i j ∧ B i j+Δ i j≤16*ε*W i j ∧ B i j+Δ i j≤W i j
    have hbase0 : 8*ε*W i j≤B i j := by
      dsimp only [B]
      have hh := mul_nonneg (ha i).1 (hW0 i j)
      nlinarith only [hh]
    have hbase1 : B i j≤(48/5 : ℝ)*ε*W i j := by
      dsimp only [B]
      have hh := mul_le_mul_of_nonneg_right (ha i).2 (hW0 i j)
      nlinarith only [hh]
    have hlow := (abs_le.mp (hΔ i j)).1
    have hupp := (abs_le.mp (hΔ i j)).2
    have hp : 0≤ε*W i j := mul_nonneg hε (hW0 i j)
    have htop : 16*ε*W i j≤W i j := by
      have hh := mul_le_mul_of_nonneg_right hsmall (hW0 i j)
      simpa only [one_mul] using hh
    refine ⟨?_,?_,?_⟩ <;> nlinarith only [hbase0,hbase1,hlow,hupp,hp,htop]
  · intro i
    rw [Finset.sum_add_distrib,hΔrow,add_zero,hrowB]
  · intro j
    rw [Finset.sum_add_distrib,hΔcol]
    dsimp only [B,e]
    have hp (i : Fin m) : (8*ε+a i)*W i j=8*ε*W i j+a i*W i j := by ring
    simp_rw [hp,Finset.sum_add_distrib,← Finset.mul_sum]
    ring

end KuramotoCore.QuarterRepair

end

#print axioms KuramotoCore.QuarterRepair.dense_bipartite_deletion
