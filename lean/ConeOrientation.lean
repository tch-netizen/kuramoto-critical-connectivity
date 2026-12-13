import ConeMoments
import ConeAxis700
import ConeUpper700
import ConeLower700
import ConeSum700

namespace KuramotoCore.Round12.Cone
open Quartic Real

theorem projections700 {n : ℕ} (hn : 0<n) (G : Graph n)
    (hd : (700/1000:ℝ)*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (ha : ConeAxis700.p.Valid) (hu : ConeUpper700.p.Valid)
    (hl : ConeLower700.p.Valid) (hs : ConeSum700.p.Valid) :
    ∀ φ : Phase n, IsLocalMinimum G φ → ¬ Synchronous φ → ∀ X Y Z R : ℝ,
    av (fun i=>cos (φ i))=X → av (fun i=>sin (φ i))=Y →
    av (fun i=>cos (2*φ i))=Z → av (fun i=>cos (4*φ i))=R →
    av (fun i=>sin (4*φ i))=0 → 9/10≤R → R<1 → 0≤Y → Y≤X →
    X≤416/10000 ∧ X+Y≤47/1000 ∧ X+6/10*Y+2/10*Z≤44/1000 ∧
    Y+6/10*X-2/10*Z≤44/1000 := by
  intro φ h hns X Y Z R hX hY hZ hR ht hr hr' hy hyx
  obtain ⟨hb₁,hb₂,hb₃,hb₄⟩ := broad_support hn G hd φ h hns hX hY hZ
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
  have he (p : Cert) (hp : p.Valid) (hμ : p.mu=7000)
      (g : Vec) (hg : p.Z=wide g) : side g (moments φ)<0 := by
    by_contra! hn'
    apply exclude hn G h p hp _ m8
    · rw [hg]
      apply frame_nonneg m0 mY mYX mR mR' _ _ _ _ hn'
      all_goals norm_num [side5,m0,m1,m2,m3,m7]
      all_goals linarith only [hb₁,hb₂,hb₃,hb₄]
    · rw [hμ]
      convert hd using 1
      norm_num
  have h1 := he ConeAxis700.p ha rfl (row5 (-41600) 1000000 0 0 0) rfl
  have h2 := he ConeUpper700.p hu rfl (row5 (-44000) 1000000 600000 200000 0) rfl
  have h3 := he ConeLower700.p hl rfl (row5 (-44000) 600000 1000000 (-200000) 0) rfl
  norm_num [side5,m0,m1,m2,m3,m7] at h1 h2 h3
  refine ⟨by linarith only [h1],?_,by linarith only [h2],by linarith only [h3]⟩
  by_contra! hsum
  apply exclude hn G h ConeSum700.p hs _ m8
  · change ∀a,0≤side (sumRows a) (moments φ)
    apply frame_nonneg m0 mY mYX mR mR'
    all_goals norm_num [side5,m0,m1,m2,m3,m7]
    all_goals linarith only [h1,h2,h3,hsum]
  · change ((7000:ℤ):ℝ)/10000*(n:ℝ) ≤ _
    convert hd using 1
    norm_num

end KuramotoCore.Round12.Cone

#print axioms KuramotoCore.Round12.Cone.projections700
