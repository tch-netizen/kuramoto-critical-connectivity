import SmallSchurData
import SmallArcTrial
import WeakTangentBounds

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open QuarterKernel.WeakTangent

structure AxisData where
  wx : ℝ
  wy : ℝ
  kx : Four
  ky : Four

def criticalAxes : AxisData :=
  ⟨2*A/(A+1),2/(A+1),![0,-KC,0,KC],![K0,-K1,-(6/5),-K1]⟩

def AxisData.fits (a : AxisData) (t : Trial) :=
  t.wx=a.wx ∧ t.wy=a.wy ∧ t.kx=a.kx ∧ t.ky=a.ky

def AxisData.base (a : AxisData) : Trial :=
  ⟨a.wx,a.wy,a.kx,a.ky,fun _=>0,fun _=>0,fun _=>0,fun _=>0,fun _=>0,
    fun _=>0,0,0,0,0⟩

theorem AxisData.fit_matrix {a : AxisData} {t : Trial} (h : a.fits t) :
    t.Gmat=a.base.Gmat := by
  funext i j
  simp only [Trial.Gmat,Trial.a,Trial.G,Trial.gR,Trial.gL,Trial.dot,Trial.k,h.1,
    h.2.1,h.2.2.1,h.2.2.2,AxisData.base]

def SchurData.Matches (v : SchurData) (t : Trial) :=
  t.proj=v.proj ∧ t.q=v.q ∧ t.gamma=v.gamma

def SchurData.Good (v : SchurData) (a : AxisData) :=
  SchurPass a.base.Gmat v.proj v.q v.gamma ∧ ∀i j,v.proj i j=v.proj j i

theorem SchurData.use {v : SchurData} {a : AxisData} {t : Trial} (h : v.Good a)
    (ha : a.fits t) (hv : v.Matches t) :
    SchurPass t.Gmat t.proj t.q t.gamma ∧ ∀i j,t.proj i j=t.proj j i := by
  rw [AxisData.fit_matrix ha,hv.1,hv.2.1,hv.2.2]
  exact h

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.SchurData.use
