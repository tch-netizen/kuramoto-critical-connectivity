import SmallModelRatio

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc SmallSign

open S7Explicit S7Algebra QuarterKernel WeakTangent

set_option maxHeartbeats 1200000

def qCoeff : Coeff where
  val := canonicalQ
  box := ⟨650569166944798802611664,650569166944798802611665⟩
  fit := by
    let a : ℝ := 650569166944798802611664/10^24
    let b : ℝ := 650569166944798802611665/10^24
    have hl : polynomial a≤0 := by norm_num [a,polynomial]
    have hu : 0≤polynomial b := by norm_num [b,polynomial]
    obtain ⟨q,hq,hz⟩ := intermediate_value_Icc (show a≤b by norm_num [a,b])
      polynomial_continuous.continuousOn ⟨hl,hu⟩
    rw [canonicalQ_eq (lt_of_lt_of_le (by norm_num [a] : 0<a) hq.1)
      (lt_of_le_of_lt hq.2 (by norm_num [b] : b<1)) hz]
    norm_num [Iv.Has,SmallSign.scale]
    dsimp [Set.mem_Icc,a,b] at hq
    constructor <;> linarith only [hq.1,hq.2]

theorem qCoeff_val : qCoeff.val=canonicalQ := rfl

def dCoeff : Coeff :=
  ratioCoeff d (1+qCoeff) 2 825284583472399401305832 825284583472399401305833
    (by norm_num [qCoeff_val,d,criticalD]) (by decide +kernel)

theorem dCoeff_val : dCoeff.val=d := rfl

def lCoeff : Coeff := 1+2*dCoeff

theorem lCoeff_val : lCoeff.val=L := by norm_num [lCoeff,dCoeff_val,L]

def wCoeff : Coeff :=
  ratioCoeff w (5*qCoeff^4+20*qCoeff^3+8*qCoeff^2-1) (4*(1-qCoeff)*(qCoeff+1)^3)
    1398278134020461179648900 1398278134020461179649000
    (by norm_num [qCoeff_val,w,criticalV,S7Corner.wAt]) (by decide +kernel)

theorem wCoeff_val : wCoeff.val=w := rfl

def iwCoeff : Coeff :=
  ratioCoeff (1/w) 1 wCoeff 715165299141670532863700 715165299141670532863900
    (by norm_num [wCoeff_val]) (by decide +kernel)

theorem iwCoeff_val : iwCoeff.val=1/w := rfl

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.qCoeff_val
#print axioms KuramotoCore.Round12.SmallArc.dCoeff_val
#print axioms KuramotoCore.Round12.SmallArc.lCoeff_val
#print axioms KuramotoCore.Round12.SmallArc.wCoeff_val
#print axioms KuramotoCore.Round12.SmallArc.iwCoeff_val
