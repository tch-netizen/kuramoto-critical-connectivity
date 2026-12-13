import SmallArcMix

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc
open Current (Four)
open SectorTrial (blend ws ws_pos mix Cube symmSum ws_mul ws_mul' ws_const ws_add ws_sub)

structure Tariff where
  eta0 : Point → ℝ
  eta1 : Point → ℝ
  add1 : Point → ℝ
  add3 : Point → ℝ

def Tariff.rates (r : Tariff) (m : Four) (U : Point) : Rates := fun a e=>
  r.eta0 U*mark a 0*mark e 2+r.eta1 U*mark a 1*mark e 2+
  r.add1 U/m 1*mark a 1*mark e 1+r.add3 U/m 3*mark a 3*mark e 2

theorem Tariff.weigh_rates (r : Tariff) (m : Four) (U : Point) (f : Rates) :
    weigh (r.rates m U) f=r.eta0 U*f 0 2+r.eta1 U*f 1 2+
    r.add1 U/m 1*f 1 1+r.add3 U/m 3*f 3 2 := by
  simp only [weigh,rates,add_mul,Finset.sum_add_distrib,mark]
  simp [ite_mul,mul_ite]

theorem Tariff.amount_rates (r : Tariff) (m : Four) (U : Point) :
    amount (r.rates m U)=r.eta0 U+r.eta1 U+r.add1 U/m 1+r.add3 U/m 3 := by
  simpa only [weigh_const,mul_one] using r.weigh_rates m U (fun _ _=>1)

structure Rule where
  trial : Trial
  tariff : Tariff
  scale : ℝ

namespace Rule

def first (r : Rule) (U : Point) (n : Four) :=
  r.trial.cost n U+r.tariff.add1 U*(n 2-(L-n 1)/2)+r.tariff.add3 U*(n 2-(L-n 3)/2)

def cross (r : Rule) (U : Point) (m n : Four) :=
  r.scale*(r.first U n+r.tariff.eta0 U*(m 2*n 3-m 0*(L-n 0)/2)+
    r.tariff.eta1 U*(m 2*n 3-m 1*(L-n 1)/2))

theorem cross_diag (r : Rule) (U : Point) (m : Four) (h1 : 0 < m 1) (h3 : 0 < m 3) :
    r.cross U m m = r.scale*r.trial.debit (r.tariff.rates m) m U := by
  have hg : F 1 1 m=m 1*m 2-m 1*(L-m 1)/2 := rfl
  have hk : F 3 2 m=m 2*m 3-m 3*(L-m 3)/2 := rfl
  have hu : F 0 2 m=m 2*m 3-m 0*(L-m 0)/2 := rfl
  have hv : F 1 2 m=m 2*m 3-m 1*(L-m 1)/2 := rfl
  unfold Trial.debit Prices.fee Trial.prices
  dsimp only
  rw [Tariff.weigh_rates,hg,hk,hu,hv]
  unfold cross first
  field_simp
  ring

variable {w : Four}

theorem avg_first (r : Rule) (C : Fin 4 → Four) (U : Point) (hs : ∑i,w i=1) :
    ws w (fun i=>r.first U (C i))=r.first U (blend w C) := by
  simp only [first,Trial.cost,Trial.body,blend,div_eq_mul_inv,ws_add,ws_sub,ws_mul,
    ws_mul',ws_const hs]

theorem avg_cross (r : Rule) (C : Fin 4 → Four) (U : Point) (hs : ∑i,w i=1) :
    ws w (fun i=>ws w (fun j=>r.cross U (C i) (C j)))=
    r.cross U (blend w C) (blend w C) := by
  have hj (i : Fin 4) : ws w (fun j=>r.cross U (C i) (C j))=
      r.cross U (C i) (blend w C) := by
    unfold cross
    simp only [div_eq_mul_inv,ws_mul,ws_add,ws_sub,ws_mul',ws_const hs,avg_first r C U hs]
    rfl
  simp_rw [hj]
  unfold cross
  simp only [div_eq_mul_inv,ws_mul,ws_add,ws_sub,ws_mul',ws_const hs]
  rfl

end Rule

def Cubic (C : Fin 4 → Four) (R : Fin 4 → Rule) : Prop :=
  ∀U : Point,U.Valid → ∀i j k : Fin 4,
    symmSum (fun a b c=>(R a).cross U (C b) (C c)) i j k≤0

theorem exclude_cubic (C : Fin 4 → Four) (R : Fin 4 → Rule)
    (hp : ∀i,0<C i 1 ∧ 0<C i 3) (ha : ∀i,0<(R i).scale)
    (ht : ∀i,(R i).trial.Good)
    (hq : ∀w : Four,(∀i,0≤w i) → ∑i,w i=1 →
      ∀i,((R i).trial.prices ((R i).tariff.rates (blend w C))).Valid (blend w C))
    (hc : Cubic C R) : Excludes C := by
  refine exclude_blend C (fun i=>(R i).trial) (fun i=>(R i).tariff.rates)
    (fun i=>(R i).scale) ha ht hq ?_
  intro w hw hs U hu
  have h1 : 0<blend w C 1 := ws_pos hw hs (fun i=>(hp i).1)
  have h3 : 0<blend w C 3 := ws_pos hw hs (fun i=>(hp i).2)
  have hh := mix_nonpos hw _ (hc U hu)
  unfold mix at hh
  simp_rw [Rule.avg_cross _ C U hs,Rule.cross_diag _ U _ h1 h3] at hh
  exact hh

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Rule.avg_cross
#print axioms KuramotoCore.Round12.SmallArc.exclude_cubic
