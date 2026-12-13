import ConeMovingFrame

namespace KuramotoCore.Round12.Cone.Moving
open Quartic Real

theorem projections6975 {n : ℕ} (hn : 0<n) (G : Graph n)
    (hd : (6975/10000:ℝ)*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (ha₀ : ConeAxis6929.p.Valid) (hu₀ : ConeUpper6929.p.Valid)
    (hl₀ : ConeLower6929.p.Valid) (hs₀ : ConeSum6929.p.Valid)
    (ha : ConeAxis6975.p.Valid) (hu : ConeUpper6975.p.Valid)
    (hl : ConeLower6975.p.Valid) (hs : ConeSum6975.p.Valid) :
    ∀ φ : Phase n, IsLocalMinimum G φ → ¬ Synchronous φ → ∀ X Y Z R : ℝ,
    av (fun i=>cos (φ i))=X → av (fun i=>sin (φ i))=Y →
    av (fun i=>cos (2*φ i))=Z → av (fun i=>cos (4*φ i))=R →
    av (fun i=>sin (4*φ i))=0 → 9/10≤R → R<1 → 0≤Y → Y≤X →
    X≤442/10000*(1-15/10*(1-R)) ∧ X+Y≤5/100*(1-11/10*(1-R)) ∧ X+6/10*Y+2/10*Z≤48/1000*(1-133/100*(1-R)) ∧
    Y+6/10*X-2/10*Z≤48/1000*(1-133/100*(1-R)) := by
  intro φ h hns X Y Z R hX hY hZ hR ht hr hr' hy hyx
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  obtain ⟨b₁,b₂,b₃,b₄⟩ := Root.projections6929 hn G (by linarith only [hd,hp])
    ha₀ hu₀ hl₀ hs₀ φ h hns X Y Z R hX hY hZ hR ht hr hr' hy hyx
  have m0 : moments φ 0=1 := av_const hn 1
  have m1 : moments φ 1=X := hX
  have m2 : moments φ 2=Y := hY
  have m3 : moments φ 3=Z := hZ
  have m7 : moments φ 7=R := hR
  have m8 : moments φ 8=0 := ht
  have mY : 0≤moments φ 2 := by rw [m2]; exact hy
  have mYX : moments φ 2≤moments φ 1 := by rw [m1,m2]; exact hyx
  have mR : 9/10≤moments φ 7 := by rw [m7]; exact hr
  have mR' : moments φ 7<1 := by rw [m7]; exact hr'
  have he (p : Cert) (hp : p.Valid) (hμ : p.mu=6975)
      {a b c d goal : Vec} (hz : p.Z=frame10 a b c d goal)
      (hg : 0≤side a (moments φ)) (hi : 0≤side b (moments φ))
      (hj : 0≤side c (moments φ)) (hk : 0≤side d (moments φ)) :
      side goal (moments φ)<0 := by
    by_contra! hn'
    apply exclude hn G h p hp _ m8
    · rw [hz]
      exact frame10_nonneg m0 mY mYX mR mR' hg hi hj hk hn'
    · rw [hμ]
      exact hd
  have h1 : side (row5 22100 1000000 0 0 (-66300)) (moments φ)<0 := by
    refine he ConeAxis6975.p ha rfl extAxis ?_ ?_ ?_ ?_
    all_goals norm_num [side5,m0,m1,m2,m3,m7]
    all_goals linarith only [b₁,b₂,b₃,b₄]
  norm_num [side5,m0,m1,m2,m3,m7] at h1
  have h2 : side (row5 15840 1000000 600000 200000 (-63840)) (moments φ)<0 := by
    refine he ConeUpper6975.p hu rfl extUpper ?_ ?_ ?_ ?_
    all_goals norm_num [side5,m0,m1,m2,m3,m7]
    all_goals linarith only [b₁,b₂,b₃,b₄,h1]
  norm_num [side5,m0,m1,m2,m3,m7] at h2
  have h3 : side (row5 15840 600000 1000000 (-200000) (-63840)) (moments φ)<0 := by
    refine he ConeLower6975.p hl rfl extLower ?_ ?_ ?_ ?_
    all_goals norm_num [side5,m0,m1,m2,m3,m7]
    all_goals linarith only [b₁,b₂,b₃,b₄,h1,h2]
  norm_num [side5,m0,m1,m2,m3,m7] at h3
  have h4 : side (row5 5000 1000000 1000000 0 (-55000)) (moments φ)<0 := by
    refine he ConeSum6975.p hs rfl extSum ?_ ?_ ?_ ?_
    all_goals norm_num [side5,m0,m1,m2,m3,m7]
    all_goals linarith only [b₁,b₂,b₃,b₄,h1,h2,h3]
  norm_num [side5,m0,m1,m2,m3,m7] at h4
  exact ⟨by linarith only [h1],by linarith only [h4],
    by linarith only [h2],by linarith only [h3]⟩

end KuramotoCore.Round12.Cone.Moving

#print axioms KuramotoCore.Round12.Cone.Moving.projections6975
