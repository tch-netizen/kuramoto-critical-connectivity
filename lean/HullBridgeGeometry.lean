import HullBridgeDefs

namespace KuramotoCore.Round12.Hull.Bridge

private theorem plane_coords {X Y a b : ℝ} (ha : 0<a) (hab : a<b) (hba : b<2*a)
    (hy : 0≤Y) (hyx : Y≤X) (hx : X≤a) (hxy : X+Y≤b) :
    ∃ u v w d : ℝ, 0≤u ∧ 0≤v ∧ 0≤w ∧ 0≤d ∧ u+v+w+d=1 ∧
      X=(b/2)*v+a*w+a*d ∧ Y=(b/2)*v+(b-a)*d := by
  have hb := ha.trans hab
  have hz : 0<b-a := sub_pos.mpr hab
  have hq : 0<2*a-b := sub_pos.mpr hba
  rcases le_total (a*Y) ((b-a)*X) with h|h
  · have hc : Y/(b-a)≤X/a := (div_le_div_iff₀ hz ha).mpr (by linarith only [h])
    have ht : X/a≤1 := (div_le_iff₀ ha).mpr (by linarith only [hx])
    refine ⟨1-X/a,0,X/a-Y/(b-a),Y/(b-a),sub_nonneg.mpr ht,le_rfl,
      sub_nonneg.mpr hc,div_nonneg hy hz.le,by ring,?_,?_⟩
    · linarith only [div_mul_cancel₀ X ha.ne']
    · linarith only [div_mul_cancel₀ Y hz.ne']
  · have hc : (X-Y)/(2*a-b)≤(X+Y)/b := by
      apply (div_le_div_iff₀ hq hb).mpr
      linarith only [h]
    have ht : (X+Y)/b≤1 := (div_le_iff₀ hb).mpr (by linarith only [hxy])
    refine ⟨1-(X+Y)/b,(X+Y)/b-(X-Y)/(2*a-b),0,(X-Y)/(2*a-b),
      sub_nonneg.mpr ht,sub_nonneg.mpr hc,le_rfl,
      div_nonneg (sub_nonneg.mpr hyx) hq.le,by ring,?_,?_⟩ <;>
      linarith only [div_mul_cancel₀ (X+Y) hb.ne',div_mul_cancel₀ (X-Y) hq.ne']

private theorem coord_x (p : Plan) (t : ℝ) :
    coord p.vx t =
      ![0,0,cap p.diag t/2,cap p.diag t/2,cap p.axis t,cap p.axis t,cap p.axis t,cap p.axis t] := by
  funext i
  fin_cases i <;> norm_num [coord,Plan.vx,cap,line] <;> ring

private theorem coord_y (p : Plan) (t : ℝ) :
    coord p.vy t =
      ![0,0,cap p.diag t/2,cap p.diag t/2,0,0,cap p.diag t-cap p.axis t,
        cap p.diag t-cap p.axis t] := by
  funext i
  fin_cases i <;> norm_num [coord,Plan.vy,cap,line] <;> ring

private theorem coord_z (p : Plan) (t : ℝ) :
    coord p.vz t =
      ![-cap p.joint t,cap p.joint t,4*cap p.diag t-cap p.joint t,
        cap p.joint t-4*cap p.diag t,3*cap p.axis t-cap p.joint t,
        cap p.joint t-5*cap p.axis t,5*cap p.diag t-2*cap p.axis t-cap p.joint t,
        cap p.joint t-2*cap p.axis t-3*cap p.diag t] := by
  funext i
  fin_cases i <;> norm_num [coord,Plan.vz,cap,line] <;> ring

set_option maxHeartbeats 1000000 in
theorem coords {p : Plan} {t X Y Z : ℝ} (ha : 0<cap p.axis t)
    (hab : cap p.axis t<cap p.diag t) (hba : cap p.diag t<2*cap p.axis t)
    (hc : 4*cap p.diag t<cap p.joint t) (hy : 0≤Y) (hyx : Y≤X)
    (hx : X≤cap p.axis t) (hxy : X+Y≤cap p.diag t)
    (hu : 5*X+3*Y+Z≤cap p.joint t)
    (hl : 3*X+5*Y-Z≤cap p.joint t) :
    ∃ w, Coords p t w X Y Z := by
  let c := cap p.joint t
  let r := (Z+c-3*X-5*Y)/(2*c-8*X-8*Y)
  have hp : 0<2*c-8*X-8*Y := by unfold c; linarith only [hc,hxy]
  have hr : 0≤r := div_nonneg (by unfold c; linarith only [hl]) hp.le
  have hr' : 0≤1-r := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hp).mpr
    unfold c
    linarith only [hu]
  have hz : Z=(1-r)*(-cap p.joint t+3*X+5*Y)+r*(cap p.joint t-5*X-3*Y) := by
    have he : r*(2*c-8*X-8*Y)=Z+c-3*X-5*Y := div_mul_cancel₀ _ hp.ne'
    unfold c at he
    linarith only [he]
  obtain ⟨a,b,u,d,h₁,h₂,h₃,h₄,hg,hX,hY⟩ := plane_coords ha hab hba hy hyx hx hxy
  refine ⟨![(1-r)*a,r*a,(1-r)*b,r*b,(1-r)*u,r*u,(1-r)*d,r*d],?_⟩
  constructor
  · intro i
    fin_cases i <;> norm_num <;> positivity
  · norm_num [Fin.sum_univ_succ]
    linarith only [hg]
  · rw [coord_x,hX]
    norm_num [Fin.sum_univ_succ]
    ring
  · rw [coord_y,hY]
    norm_num [Fin.sum_univ_succ]
    ring
  · rw [coord_z,hz,hX,hY]
    norm_num [Fin.sum_univ_succ]
    linarith only [congrArg (fun u=>cap p.joint t*u) hg,congrArg (fun u=>r*cap p.joint t*u) hg]

#print axioms coords

end KuramotoCore.Round12.Hull.Bridge
