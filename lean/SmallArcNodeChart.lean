import SmallArcNodePhysical
import SmallArcPointEval

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc SmallSign

def tagOf (P : Point) : Tag := (P.i,Model.sign P)
def radiusOf (P : Point) := |P.x|/(1+P.u)
def coordOf (P : Point) := radiusOf P/(20711/50000)

variable {P : Point}

theorem coord_bounds (hp : P.Valid) : 0≤coordOf P ∧ coordOf P≤1 := by
  have hx := hp.sector
  have hu := hp.pos
  have hl : |P.x|≤70711/100000 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at h
    exact le_of_sq_le_sq (by rw [sq_abs]; linarith only [hp.circ,h]) (by norm_num)
  have hr : radiusOf P≤20711/50000 :=
    (div_le_iff₀ (by positivity : 0<1+P.u)).mpr (by linarith only [hx,hl])
  exact ⟨by unfold coordOf radiusOf; positivity,(div_le_one (by norm_num)).mpr hr⟩

theorem coord_scale (P : Point) : 20711/50000*coordOf P=radiusOf P := by
  exact mul_div_cancel₀ _ (by norm_num : (20711:ℝ)/50000≠0)

theorem radius_circle (hp : P.Valid) :
    1+(radiusOf P)^2=2/(1+P.u) ∧ 1-(radiusOf P)^2=2*P.u/(1+P.u) := by
  have hu := hp.pos
  have hd : 0<1+P.u := by positivity
  have he : 1+(radiusOf P)^2=2/(1+P.u) := by
    unfold radiusOf
    rw [div_pow,sq_abs]
    field_simp
    linear_combination (1+P.u)*hp.circ
  refine ⟨he,?_⟩
  rw [show 1-(radiusOf P)^2=2-(1+(radiusOf P)^2) by ring,he]
  field_simp
  ring

theorem coord_chartU (hp : P.Valid) : chartU (coordOf P)=P.u := by
  have hu := hp.pos
  have hd : 0<1+P.u := by positivity
  rw [chartU,denP,denQ,coord_scale,(radius_circle hp).1,(radius_circle hp).2]
  field_simp

theorem coord_chartH (hp : P.Valid) : chartH (coordOf P)=|P.z| := by
  have hu := hp.pos
  have hd : 0<1+P.u := by positivity
  rw [chartH,denP,coord_scale,(radius_circle hp).2,Point.z,abs_div,abs_of_pos hu]
  unfold radiusOf
  field_simp
  ring

theorem coord_chartZ (hp : P.Valid) : chartZ (Model.sign P) (coordOf P)=P.z := by
  rw [chartZ,coord_chartH hp]
  by_cases he : P.z<0
  · simp [Model.sign,he,abs_of_neg he]
  · simp [Model.sign,he,abs_of_nonneg (le_of_not_gt he)]

theorem coord_spot (a : Model) (hp : P.Valid) :
    a.spot (tagOf P) (coordOf P)=a.trial.node P := by
  simp only [Model.spot,tagOf,Model.node,coord_chartZ hp,coord_chartH hp,coord_chartU hp]
  rfl

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.coord_bounds
#print axioms KuramotoCore.Round12.SmallArc.coord_spot
