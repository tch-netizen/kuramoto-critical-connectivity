import SmallSchurBand

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open QuarterKernel.WeakTangent RationalInterval

theorem axisX_box :
    10079002/10000000≤2*A/(A+1) ∧ 2*A/(A+1)≤10079004/10000000 := by
  have hp : 0<A+1 := by linarith only [A_box.1]
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [A_box.1,A_box.2]

theorem axisY_box :
    9920996/10000000≤2/(A+1) ∧ 2/(A+1)≤9920998/10000000 := by
  have hp : 0<A+1 := by linarith only [A_box.1]
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [A_box.1,A_box.2]

theorem axisXC_box :
    14173781/10000000≤2*A/(A+1)*KC ∧ 2*A/(A+1)*KC≤14173786/10000000 := by
  apply mul_bounds axisX_box KC_box <;> norm_num

theorem axisY0_box :
    13896024/10000000≤2/(A+1)*K0 ∧ 2/(A+1)*K0≤13896030/10000000 := by
  apply mul_bounds axisY_box K0_box <;> norm_num

theorem axisY1_box :
    2423706/10000000≤2/(A+1)*K1 ∧ 2/(A+1)*K1≤2423708/10000000 := by
  apply mul_bounds axisY_box K1_box <;> norm_num

def diagBound : Four := ![3946371/1000000,4052424/1000000,3428623/1000000,4052424/1000000]
def offLo : Four := ![2564609/1000000,2850268/1000000,2850268/1000000,2564609/1000000]
def offHi : Four := ![2564611/1000000,2850270/1000000,2850270/1000000,2564611/1000000]

set_option maxHeartbeats 1800000

theorem crit_diag (i : Fin 4) : diagBound i≤criticalAxes.base.a i := by
  have hx := mul_lower axisXC_box KC_box (L:=19932137/10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hy := mul_lower axisY0_box K0_box (L:=19463719/10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hz := mul_lower axisY1_box K1_box (L:=592112/10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  fin_cases i <;> norm_num [diagBound,Trial.a,Trial.dot,Trial.k,criticalAxes,AxisData.base] <;>
    linarith only [hx,hy,hz,axisY_box.1]

def AxisData.off (a : AxisData) : Four :=
  ![(a.wx*(0-1)*a.kx ⟨0,by decide⟩+a.wy*(1-0)*a.ky ⟨0,by decide⟩)+
    (a.wx*(0-1)*a.kx ⟨1,by decide⟩+a.wy*(1-0)*a.ky ⟨1,by decide⟩),
    (a.wx*(-1-0)*a.kx ⟨1,by decide⟩+a.wy*(0-1)*a.ky ⟨1,by decide⟩)+
    (a.wx*(-1-0)*a.kx ⟨2,by decide⟩+a.wy*(0-1)*a.ky ⟨2,by decide⟩),
    (a.wx*(0-(-1))*a.kx ⟨2,by decide⟩+a.wy*(-1-0)*a.ky ⟨2,by decide⟩)+
    (a.wx*(0-(-1))*a.kx ⟨3,by decide⟩+a.wy*(-1-0)*a.ky ⟨3,by decide⟩),
    (a.wx*(1-0)*a.kx ⟨3,by decide⟩+a.wy*(0-(-1))*a.ky ⟨3,by decide⟩)+
    (a.wx*(1-0)*a.kx ⟨0,by decide⟩+a.wy*(0-(-1))*a.ky ⟨0,by decide⟩)]

theorem AxisData.off_eq (a : AxisData) (i : Fin 4) : a.base.G i=a.off i := by
  fin_cases i <;> rfl

theorem crit_off (i : Fin 4) :
    offLo i≤criticalAxes.base.G i ∧ criticalAxes.base.G i≤offHi i := by
  rw [AxisData.off_eq]
  fin_cases i <;> norm_num [offLo,offHi,AxisData.off,criticalAxes] <;>
    constructor <;> linarith only [axisXC_box.1,axisXC_box.2,axisY0_box.1,axisY0_box.2,
      axisY1_box.1,axisY1_box.2,axisY_box.1,axisY_box.2]

theorem critical_lower {v : SchurData}
    (hd : ∀i,v.matrix i i+4/100+3*(2/1000000)≤diagBound i)
    (ho : ∀i,-2/1000000≤ -offHi i-v.matrix i (i+1) ∧
      -offLo i-v.matrix i (i+1)≤2/1000000) :
    AxisBound criticalAxes v (2/1000000) := by
  refine ⟨fun i=>(hd i).trans (crit_diag i),?_⟩
  intro i
  apply abs_le.mpr
  constructor <;> linarith only [(ho i).1,(ho i).2,(crit_off i).1,(crit_off i).2]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.critical_lower
