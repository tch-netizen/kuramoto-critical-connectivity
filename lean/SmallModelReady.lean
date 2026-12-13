import SmallModelFinance
import SmallSchurCritical

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc SmallSign

open SectorTrial (blend)
open QuarterKernel.WeakTangent (A KC K0 K1 w)

theorem starG_eq : starG.val=criticalAxes.base.G 0 ∧ starG.val=criticalAxes.base.G 3 := by
  rw [AxisData.off_eq,AxisData.off_eq,show (3:Fin 4)=⟨3,by decide⟩ by rfl]
  constructor <;>
    norm_num [starG,criticalAxes,AxisData.off,kCCoeff,kZeroCoeff,kOneCoeff,axCoeff,ayCoeff,
      ratioCoeff] <;> ring

def Model.Tangent (a : Model) := a.taper 0=true →
  a.trial.G 0=starG.val ∧ a.trial.G 3=starG.val ∧
  ∀s,(a.right 0 s 0).val=starFlat.val ∧ (a.left 0 s 0).val=starFlat.val ∧
    (a.left 1 s 0).val=starSteep.val ∧ (a.right 3 s 0).val=starSteep.val

def Model.Roots (a : Model) := ∀i s,(a.B i s 0).val=0

structure Model.Ready (a : Model) (b : Bounds) : Prop where
  positive : 0<a.rule.scale
  sane : a.trial.Sane
  squares : a.Squares
  rates : ∀m : Four,b.Holds m → (a.trial.prices (a.tariff.rates m)).Valid m
  roots : a.Roots
  tangent : a.Tangent

theorem pack_ready {f : Frame} {v : SchurData} {z : Curve} {b : Bounds}
    (h : (packModel f v z b).Squares)
    (hp : (packModel f v z b).Priced) (hf : z.Funds b) (he : f.x.val+f.y.val=2)
    (hr : ∀i s,z.B i s 0=0) (ht : (packModel f v z b).Tangent) :
    (packModel f v z b).Ready b := by
  obtain ⟨h₁,h₂⟩ := Model.sane hp he
  refine ⟨h₁,h₂,h,fun _=>Curve.rates_valid f v hf,?_,ht⟩
  intro i s
  change (z.B i s 0).val=0
  simp [hr]

theorem pack_star {v : SchurData} {z : Curve} {b : Bounds}
    (hf : ∀s,z.right 0 s 0=starFlat ∧ z.left 0 s 0=starFlat ∧
      z.left 1 s 0=starSteep ∧ z.right 3 s 0=starSteep) :
    (packModel starFrame v z b).Tangent := by
  intro _
  have hg (i : Fin 4) : (packModel starFrame v z b).trial.G i=criticalAxes.base.G i := by
    rw [←starFrame_axes]
    rfl
  refine ⟨(hg 0).trans starG_eq.1.symm,(hg 3).trans starG_eq.2.symm,?_⟩
  intro s
  exact ⟨congrArg Coeff.val (hf s).1,congrArg Coeff.val (hf s).2.1,
    congrArg Coeff.val (hf s).2.2.1,congrArg Coeff.val (hf s).2.2.2⟩

def Prepared (i : Fin 12) (b : Bounds) (a : Fin 4 → Model) :=
  (∀j,b.Holds (corners i j)) ∧ (∀j,(a j).Ready b)

theorem Prepared.excludes {i : Fin 12} {b : Bounds} {a : Fin 4 → Model}
    (h : Prepared i b a) (hc : Cubic (corners i) (fun j=>(a j).rule))
    (hp : ∀j,paid (a j).trial.field (a j).trial.payment) :
    Excludes (corners i) := by
  refine exclude_cubic _ _ (fun j=>⟨(h.1 j).p1,(h.1 j).p3⟩)
    (fun j=>(h.2 j).positive) (fun j=>⟨(h.2 j).sane,(h.2 j).squares.1,hp j⟩) ?_ hc
  intro w hw hs j
  exact (h.2 j).rates _ (Bounds.blend_holds hw hs h.1)

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.starG_eq
#print axioms KuramotoCore.Round12.SmallArc.pack_ready
#print axioms KuramotoCore.Round12.SmallArc.pack_star
#print axioms KuramotoCore.Round12.SmallArc.Prepared.excludes
