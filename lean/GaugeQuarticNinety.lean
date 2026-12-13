import GaugeQuarticRange

namespace KuramotoCore.Round12.Quartic.Gauge

theorem cover_ninety
    (hw : Excluded ⟨0,450,6000,8300⟩)
    (hl : Excluded ⟨0,340,8300,9000⟩)
    (hm : Excluded ⟨340,450,8300,9000⟩)
    (hh : Excluded ⟨450,1150,6000,9000⟩)
    {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (hd : (6929/10000:ℝ)*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (hlo : (3/5:ℝ)*(n:ℝ)≤Real.sqrt (orderNormSq (fun x=>4*θ x))) :
    (9/10:ℝ)*(n:ℝ)<Real.sqrt (orderNormSq (fun x=>4*θ x)) := by
  apply exclusion_cover hn G h hns hd (3/5) (9/10) hlo
  intro x y hx hx' hy hy'
  norm_num at hy hy'
  rcases le_total 450 x with ha|ha
  · exact ⟨_,hh,by decide,by decide,by simpa only [Covers,Int.cast_ofNat] using
       (show 450≤x ∧ x≤1150 ∧ 6000≤y ∧ y≤9000 from ⟨ha,hx',hy,hy'⟩)⟩
  rcases le_total y 8300 with hb|hb
  · exact ⟨_,hw,by decide,by decide,by simpa only [Covers,Int.cast_ofNat,Int.cast_zero] using
       (show 0≤x ∧ x≤450 ∧ 6000≤y ∧ y≤8300 from ⟨hx,ha,hy,hb⟩)⟩
  rcases le_total x 340 with hc|hc
  · exact ⟨_,hl,by decide,by decide,by simpa only [Covers,Int.cast_ofNat,Int.cast_zero] using
       (show 0≤x ∧ x≤340 ∧ 8300≤y ∧ y≤9000 from ⟨hx,hc,hb,hy'⟩)⟩
  · exact ⟨_,hm,by decide,by decide,by simpa only [Covers,Int.cast_ofNat] using
       (show 340≤x ∧ x≤450 ∧ 8300≤y ∧ y≤9000 from ⟨hc,ha,hb,hy'⟩)⟩

end KuramotoCore.Round12.Quartic.Gauge

#print axioms KuramotoCore.Round12.Quartic.Gauge.cover_ninety
