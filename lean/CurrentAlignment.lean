import CurrentTight
import CurrentWide
import ConeRootMoments

noncomputable section
namespace KuramotoCore.Round12.Current
open Real Quartic QuarterSupport QuarterOffsets

variable {n : ℕ}

def Region (G : Graph n) (μ R x y z : ℝ) :=
  Feasible G R x y z ∧ 0≤x ∧ 0≤y ∧ x≤90/1000 ∧ y≤90/1000 ∧ |z|≤28/100 ∧
  gap μ x y z≤122/1000*(1-R) ∧ gap μ y x (-z)≤122/1000*(1-R) ∧
  (995/1000≤R → x+y≤52/1000 ∧ gap μ x y z≤97/1000*(1-R) ∧
    gap μ y x (-z)≤97/1000*(1-R))

theorem region_of_aligned (hn : 0<n) (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    (hns : ¬Synchronous θ) {μ : ℝ} (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (hm : 6929/10000≤μ) (hm' : μ≤6930/10000)
    {R : ℝ} (hR : av (fun i=>cos (4*θ i))=R) (hs : av (fun i=>sin (4*θ i))=0)
    (hr : 9/10≤R) (h₁ : orderNormSq θ≤2353/1000000*(n:ℝ)^2) (hp : hard.Valid) :
    ∃x y z,Region G μ R x y z := by
  obtain ⟨j,m,t,ht,he⟩ := exists_decomposition θ 0
  simp only [zero_add] at he
  let x := mass j 0-mass j 2
  let y := mass j 1-mass j 3
  let z := mass j 0-mass j 1+mass j 2-mass j 3
  have hf : Feasible G R x y z :=
    ⟨θ,j,h,hns,hR,hs,fun i=>⟨t i,m i,he i,ht i⟩,(inverse_boxes _ (total_mass hn j)).symm⟩
  have hd' := (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg n)).trans hd
  obtain ⟨_,_,hz₁,hz₂⟩ := Cone.Root.broad_support hn G hd' θ h hns rfl rfl rfl
  have hz := abs_le.mpr ⟨hz₁,hz₂⟩
  obtain ⟨hx,hy,hz'⟩ := label_caps_big hn θ j m t he ht h₁ hz (hr.trans hR.ge)
  obtain ⟨hA,hB,hC,hD⟩ := hf.abs.wide hn hd hm hm' hp hr (abs_nonneg x) hx
    (abs_nonneg y) hy hz'
  refine ⟨|x|,|y|,z,hf.abs,abs_nonneg x,abs_nonneg y,hA,hB,hz',hC,hD,?_⟩
  intro hc
  obtain ⟨ha,hb,hu⟩ := label_caps hn θ j m t he ht h₁ hz (hc.trans hR.ge)
  exact hf.abs.near hn hd hm hm' hp hc (abs_nonneg x) ha (abs_nonneg y) hb hu

theorem region_of_minimum (hn : 0<n) (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    (hns : ¬Synchronous θ) {μ : ℝ} (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (hm : 6929/10000≤μ) (hm' : μ≤6930/10000)
    {R : ℝ} (hR : sqrt (orderNormSq (fun i=>4*θ i))=R*(n:ℝ))
    (hr : 9/10≤R) (h₁ : orderNormSq θ≤2353/1000000*(n:ℝ)^2) (hp : hard.Valid) :
    ∃x y z,Region G μ R x y z := by
  obtain ⟨a,ha,hb⟩ := exists_fourth_aligned_full θ
  let φ : Phase n := fun i=>θ i-a
  have hφ : IsLocalMinimum G φ := by
    simpa only [PhaseSymmetries.rotate,φ,sub_eq_add_neg] using
      (PhaseSymmetries.localMinimum_rotate_iff G θ (-a)).mpr h
  have hns' : ¬Synchronous φ := by
    intro hh
    apply hns
    intro i j
    obtain ⟨k,hk⟩ := hh i j
    unfold φ at hk
    exact ⟨k,by linarith only [hk]⟩
  refine region_of_aligned hn G hφ hns' hd hm hm' ?_ ?_ hr ?_ hp
  · unfold av φ
    rw [ha,hR,mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne' : (n:ℝ)≠0)]
  · unfold av φ
    rw [hb,zero_div]
  · unfold φ
    rwa [orderNormSq_sub_const]

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.region_of_minimum
