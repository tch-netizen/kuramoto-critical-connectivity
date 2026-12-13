import ConeRootOrientation
import ArcAlignedShift
import EndpointDegree
import GaugeQuarticFourth90
import ProjectiveRepresentative

namespace KuramotoCore.Round12.Cone.Root
open Real QuarterOffsets Quartic
variable {n : ℕ}

/-- Choose one of the four aligned axes with nonnegative dominant projection. -/
private theorem orient_axis6929 (θ : Phase n) (α : ℝ) :
    ∃ i : Fin 4, |∑j,sin (θ j-(α+QuarterSupport.angle i))| ≤
      ∑j,cos (θ j-(α+QuarterSupport.angle i)) := by
  let X := ∑j,cos (θ j-α)
  let Y := ∑j,sin (θ j-α)
  have ha (i : Fin 4) : (∑j,cos (θ j-(α+QuarterSupport.angle i)))=X*Arc.C i+Y*Arc.S i := by
    simp only [←sub_sub,cos_sub _ (QuarterSupport.angle i),(QuarterSupport.angle_trig i).1,
      (QuarterSupport.angle_trig i).2,Finset.sum_add_distrib,←Finset.sum_mul]
    rfl
  have hb (i : Fin 4) : (∑j,sin (θ j-(α+QuarterSupport.angle i)))=Y*Arc.C i-X*Arc.S i := by
    simp only [←sub_sub,sin_sub _ (QuarterSupport.angle i),(QuarterSupport.angle_trig i).1,
      (QuarterSupport.angle_trig i).2,Finset.sum_sub_distrib,←Finset.sum_mul]
    rfl
  simp only [ha,hb]
  rcases le_total |Y| |X| with h|h
  · rcases le_total 0 X with hx|hx
    · refine ⟨0,?_⟩
      change |Y*1-X*0|≤X*1+Y*0
      simpa only [mul_one,mul_zero,sub_zero,add_zero,abs_of_nonneg hx] using h
    · refine ⟨2,?_⟩
      change |Y*(-1)-X*0|≤X*(-1)+Y*0
      simpa only [mul_neg_one,mul_zero,sub_zero,add_zero,abs_neg,abs_of_nonpos hx] using h
  · rcases le_total 0 Y with hy|hy
    · refine ⟨1,?_⟩
      change |Y*0-X*1|≤X*0+Y*1
      simpa only [mul_one,mul_zero,zero_sub,zero_add,abs_neg,abs_of_nonneg hy] using h
    · refine ⟨3,?_⟩
      change |Y*0-X*(-1)|≤X*0+Y*(-1)
      simpa only [mul_neg_one,mul_zero,zero_sub,zero_add,abs_neg,abs_of_nonpos hy] using h

private theorem reflect_minimum6929 (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    (hns : ¬ Synchronous θ) (β : ℝ) (hs : (∑j,sin (4*θ j-4*β))=0) : ∃ φ : Phase n, IsLocalMinimum G φ ∧ ¬ Synchronous φ ∧
      (∑j,cos (φ j))=(∑j,cos (θ j-β)) ∧
      (∑j,sin (φ j))=|∑j,sin (θ j-β)| ∧
      (∑j,cos (2*φ j))=(∑j,cos (2*θ j-2*β)) ∧
      (∑j,cos (4*φ j))=(∑j,cos (4*θ j-4*β)) ∧
      (∑j,sin (4*φ j))=0 := by
  have hm : IsLocalMinimum G (fun j=>θ j-β) := by
    simpa only [PhaseSymmetries.rotate,sub_eq_add_neg] using
      (PhaseSymmetries.localMinimum_rotate_iff G θ (-β)).mpr h
  have hns' : ¬ Synchronous (fun j=>θ j-β) := by
    intro hsync
    apply hns
    intro i j
    obtain ⟨k,hk⟩ := hsync i j
    exact ⟨k,by dsimp only at hk; linarith only [hk]⟩
  rcases le_total 0 (∑j,sin (θ j-β)) with hy|hy
  · refine ⟨_,hm,hns',?_⟩
    simp only [mul_sub,hs,abs_of_nonneg hy,and_self]
  · refine ⟨_,Projective.localMinimum_phase_neg G hm,Projective.nonsynchronous_phase_neg hns',?_⟩
    simp only [mul_neg,cos_neg,sin_neg,mul_sub,Finset.sum_neg_distrib,abs_of_nonpos hy,
      hs,neg_zero,and_self]


theorem radial6929 {X Y : ℝ} (hy : 0≤Y) (hyx : Y≤X)
    (h₁ : X≤48/1000) (h₂ : X+Y≤55/1000) :
    X^2+Y^2≤2353/1000000 := by
  have hx := hy.trans hyx
  rcases le_total X (55/2000) with hl|hl
  · linarith only [pow_le_pow_left₀ hx hl 2,pow_le_pow_left₀ hy (hyx.trans hl) 2]
  · have h : Y≤55/1000-X := by linarith only [h₂]
    have hs := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h₁)
    linarith only [hs,pow_le_pow_left₀ hy h 2,h₁]

theorem oriented6929 (hn : 0<n) (G : Graph n)
    (hd : (6929/10000:ℝ)*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (hA : ConeAxis6929.p.Valid) (hU : ConeUpper6929.p.Valid)
    (hL : ConeLower6929.p.Valid) (hS : ConeSum6929.p.Valid) :
    ∃ φ : Phase n, IsLocalMinimum G φ ∧ ¬Synchronous φ ∧
      orderNormSq φ=orderNormSq θ ∧
      av (fun i=>sin (4*φ i))=0 ∧ 9/10≤av (fun i=>cos (4*φ i)) ∧
      av (fun i=>cos (4*φ i))<1 ∧
      ∃ X Y Z : ℝ, av (fun i=>cos (φ i))=X ∧ av (fun i=>sin (φ i))=Y ∧
        av (fun i=>cos (2*φ i))=Z ∧ 0≤Y ∧ Y≤X ∧
        X≤48/1000 ∧ X+Y≤55/1000 ∧ X+6/10*Y+2/10*Z≤532/10000 ∧
        Y+6/10*X-2/10*Z≤532/10000 := by
  classical
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hpre : G.Preconnected := by
    apply preconnected_of_minDegree G
    change n < 2*(minimumDegree G+1)
    exact_mod_cast (by linarith only [hd,hn'] : (n:ℝ)<2*((minimumDegree G:ℝ)+1))
  have h₄ := Quartic.closed_fourth_lower90 hn G h hns (by linarith only [hd,hn'])
  have h₄' : sqrt (orderNormSq (fun j=>4*θ j))<(n:ℝ) := by
    apply (Real.sqrt_lt (orderNormSq_nonneg _) hn'.le).mpr
    refine (orderNormSq_le_card_sq _).lt_of_ne ?_
    intro he
    exact hns (QuarterSupport.synchronous_of_fourfold_synchronous G hpre h
      ((orderNormSq_eq_card_sq_iff _).mp he))
  obtain ⟨α,ha,hb⟩ := exists_fourth_aligned_full θ
  simp only [mul_sub] at ha hb
  obtain ⟨i,hi⟩ := orient_axis6929 θ α
  let β := α+QuarterSupport.angle i
  obtain ⟨hc,hs⟩ := Arc.aligned_turn θ α (h₄.le.trans ha.ge) hb i
  obtain ⟨φ,hφ,hns',hx,hy,_,hr',hs'⟩ := reflect_minimum6929 G h hns β hs
  have hrLo : 9/10≤av (fun i=>cos (4*φ i)) := by
    rw [av,hr',le_div_iff₀ hn']
    exact hc
  have hrHi : av (fun i=>cos (4*φ i))<1 := by
    rw [av,hr',div_lt_iff₀ hn',one_mul]
    exact lt_of_le_of_lt ((le_abs_self _).trans (abs_cosOrder_sub_le (fun j=>4*θ j) (4*β))) h₄'
  have hsin : av (fun i=>sin (4*φ i))=0 := by rw [av,hs',zero_div]
  have hy0 : 0≤av (fun i=>sin (φ i)) := by
    rw [av,hy]
    exact div_nonneg (abs_nonneg _) hn'.le
  have hyx : av (fun i=>sin (φ i))≤av (fun i=>cos (φ i)) := by
    rw [av,av,hy,hx]
    exact div_le_div_of_nonneg_right hi hn'.le
  have he : orderNormSq φ=orderNormSq θ := by
    rw [←orderNormSq_sub_const θ β]
    simp only [orderNormSq,cosOrder,sinOrder,hx,hy,sq_abs]
  exact ⟨φ,hφ,hns',he,hsin,hrLo,hrHi,_,_,_,rfl,rfl,rfl,hy0,hyx,
    projections6929 hn G hd hA hU hL hS φ hφ hns' _ _ _ _ rfl rfl rfl rfl hsin hrLo hrHi hy0 hyx⟩

theorem radius_of_oriented {θ : Phase n} (hn : 0<n)
    {φ : Phase n} (he : orderNormSq φ=orderNormSq θ)
    {X Y : ℝ} (hX : av (fun i=>cos (φ i))=X) (hY : av (fun i=>sin (φ i))=Y)
    (hy : 0≤Y) (hyx : Y≤X) (h₁ : X≤48/1000) (h₂ : X+Y≤55/1000) :
    orderNormSq θ≤2353/1000000*(n:ℝ)^2 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have ha := radial6929 hy hyx h₁ h₂
  change cosOrder φ/n=X at hX
  change sinOrder φ/n=Y at hY
  rw [←hX,←hY,div_pow,div_pow,←add_div,div_le_iff₀ (by positivity : 0<(n:ℝ)^2)] at ha
  rw [←he]
  exact ha

#print axioms oriented6929
#print axioms radius_of_oriented

end KuramotoCore.Round12.Cone.Root
