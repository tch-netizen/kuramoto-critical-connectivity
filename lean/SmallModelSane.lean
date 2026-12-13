import SmallModelPack
import SmallArcModelCoeff

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc SmallSign

namespace Model

theorem tau_range {U : Point} (h : U.Valid) : 0≤tau |U.z| ∧ tau |U.z|≤1 := by
  have hz : |U.z|≤1 := by
    rw [Point.z,abs_div,abs_of_pos h.pos,div_le_iff₀ h.pos,one_mul]
    exact h.sector
  unfold tau
  constructor
  · positivity
  rw [div_le_iff₀ (by positivity)]
  linarith only [hz]

theorem b4_nonneg {v : Fin 5 → Coeff} {t : ℝ} (h : ∀i,0≤(v i).box.lo)
    (ht : 0≤t ∧ t≤1) : 0≤b4 v t := by
  have hp := sub_nonneg.mpr ht.2
  have h0 := coeff_nonneg (h 0)
  have h1 := coeff_nonneg (h 1)
  have h2 := coeff_nonneg (h 2)
  have h3 := coeff_nonneg (h 3)
  have h4 := coeff_nonneg (h 4)
  have ht' := ht.1
  unfold b4
  positivity

def Priced (a : Model) :=
  0<a.scale.box.lo ∧ 0≤a.wx.box.lo ∧ 0≤a.wy.box.lo ∧ 0≤a.beta.box.lo ∧
  0≤a.delta.box.lo ∧ (∀i,0≤(a.gRC i+a.gLC i).box.lo) ∧
  ∀i s j,0≤(a.right i s j).box.lo ∧ 0≤(a.left i s j).box.lo ∧
    0≤(a.B i s j).box.lo ∧ 0≤(a.E i s j).box.lo

instance (a : Model) : Decidable a.Priced := by unfold Priced; infer_instance

theorem sane {a : Model} (ha : a.Priced) (hxy : a.wx.val+a.wy.val=2) :
    0<a.rule.scale ∧ a.trial.Sane := by
  obtain ⟨hs,hx,hy,hb,hd,hg,hp⟩ := ha
  refine ⟨coeff_pos hs,coeff_nonneg hx,coeff_nonneg hy,hxy,coeff_nonneg hb,coeff_nonneg hd,?_⟩
  intro U hu
  have ht := tau_range hu
  have hr := b4_nonneg (fun j=>(hp U.i (sign U) j).1) ht
  have hl := b4_nonneg (fun j=>(hp U.i (sign U) j).2.1) ht
  have hB := b4_nonneg (fun j=>(hp U.i (sign U) j).2.2.1) ht
  have hE := b4_nonneg (fun j=>(hp U.i (sign U) j).2.2.2) ht
  have hj := coeff_nonneg (hg U.i)
  rw [Coeff.val_add,gRC_val,gLC_val] at hj
  refine ⟨add_nonneg hj (div_nonneg (add_nonneg hr hl) (by norm_num)),
    mul_nonneg (abs_nonneg _) hB,?_⟩
  exact mul_nonneg (ite_nonneg (abs_nonneg U.z) zero_le_one) hE

end Model

theorem starFrame_sum : starFrame.x.val+starFrame.y.val=2 := by
  have hp : 0<QuarterKernel.WeakTangent.A+1 := by
    linarith only [QuarterKernel.WeakTangent.A_box.1]
  change 2*QuarterKernel.WeakTangent.A/(QuarterKernel.WeakTangent.A+1)+
    2/(QuarterKernel.WeakTangent.A+1)=2
  rw [←add_div,div_eq_iff hp.ne']
  ring

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Model.tau_range
#print axioms KuramotoCore.Round12.SmallArc.Model.sane
#print axioms KuramotoCore.Round12.SmallArc.starFrame_sum
