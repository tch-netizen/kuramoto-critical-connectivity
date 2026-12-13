import Hull700Defs

namespace KuramotoCore.Round12.Hull

/-- A triangulation of the first-moment quadrilateral by its 54/416 ray. -/
private theorem plane_coords {X Y : ℝ} (hy : 0≤Y) (hyx : Y≤X) (hx : X≤416/10000)
    (hxy : X+Y≤47/1000) :
    ∃ a b c d : ℝ, 0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧ a+b+c+d=1 ∧
      X=(235*b+416*c+416*d)/10000 ∧ Y=(235*b+54*d)/10000 := by
  rcases le_total (416*Y) (54*X) with h|h
  · refine ⟨1-10000*X/416,0,10000*X/416-10000*Y/54,10000*Y/54,
      by linarith only [hx],le_rfl,by linarith only [h],by linarith only [hy],?_⟩
    exact ⟨by ring,by ring,by ring⟩
  · refine ⟨1-10000*(X+Y)/470,(416*Y-54*X)*10000/(362*235),0,(X-Y)*10000/362,
      by linarith only [hxy],by linarith only [h],le_rfl,by linarith only [hyx],?_⟩
    exact ⟨by ring,by ring,by ring⟩

structure Coords700 (w : Fin 8 → ℝ) (X Y Z : ℝ) : Prop where
  pos : ∀ i,0≤w i
  total : ∑i,w i=1
  first : ∑i,w i*(vx700 i/10000)=X
  second : ∑i,w i*(vy700 i/10000)=Y
  third : ∑i,w i*(vz700 i/10000)=Z

/-- Both Z surfaces are affine. Their separation stays at least 0.064
over the whole first-moment quadrilateral. -/
theorem coords700 {X Y Z : ℝ} (hy : 0≤Y) (hyx : Y≤X) (hx : X≤416/10000)
    (hxy : X+Y≤47/1000) (hu : X+6/10*Y+2/10*Z≤44/1000)
    (hl : Y+6/10*X-2/10*Z≤44/1000) :
    ∃ w, Coords700 w X Y Z := by
  let t := (Z+22/100-3*X-5*Y)/(44/100-8*X-8*Y)
  have hp : 0<44/100-8*X-8*Y := by linarith only [hxy]
  have ht : 0≤t := div_nonneg (by linarith only [hl]) hp.le
  have ht' : 0≤1-t := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hp).mpr
    linarith only [hu]
  have hz : Z=(1-t)*(-22/100+3*X+5*Y)+t*(22/100-5*X-3*Y) := by
    have he : t*(44/100-8*X-8*Y)=Z+22/100-3*X-5*Y := div_mul_cancel₀ _ hp.ne'
    linarith only [he]
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hg,hX,hY⟩ := plane_coords hy hyx hx hxy
  refine ⟨![(1-t)*a,t*a,(1-t)*b,t*b,(1-t)*c,t*c,(1-t)*d,t*d],?_⟩
  constructor
  · intro i
    fin_cases i <;> norm_num <;> positivity
  · norm_num [Fin.sum_univ_succ]
    linarith only [hg]
  · norm_num [Fin.sum_univ_succ,vx700]
    linarith only [hX]
  · norm_num [Fin.sum_univ_succ,vy700]
    linarith only [hY]
  · rw [hz,hX,hY]
    norm_num [Fin.sum_univ_succ,vz700]
    linarith only [hg,congrArg (fun u=>t*u) hg]

#print axioms Coords700
#print axioms coords700

end KuramotoCore.Round12.Hull
