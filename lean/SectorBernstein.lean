import SectorRows
import SectorAssembly

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current QuarterSupport Real

def Arg.C (x : Arg) := cos (x.u-angle x.k)
def Arg.S (x : Arg) := sin (x.u-angle x.k)

def Arg.half (x : Arg) : Fin 8 :=
  ⟨2*x.k.val+(if x.S<0 then 1 else 0),by split <;> omega⟩

def Arg.z (x : Arg) := 3*|x.S|/(x.C+2*|x.S|)

def bern (u : ℝ) : Four := ![(1-u)^3,3*u*(1-u)^2,3*u^2*(1-u),u^3]

theorem Arg.bounds (x : Arg) : |x.S|≤x.C ∧ 0<x.C := by
  obtain ⟨t,m,he,ht⟩ := x.mem
  have hh : x.u-angle x.k=t+(m:ℝ)*(2*π) := by rw [he]; ring
  unfold Arg.C Arg.S
  rw [hh,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]
  have hi := abs_le.mp ht
  have hc : 0≤cos t := cos_nonneg_of_mem_Icc
    ⟨by linarith [pi_pos,hi.1],by linarith [pi_pos,hi.2]⟩
  have h₂ : 0≤cos (2*t) := cos_nonneg_of_mem_Icc
    ⟨by linarith [hi.1],by linarith [hi.2]⟩
  rw [cos_two_mul] at h₂
  refine ⟨le_of_sq_le_sq (by rw [sq_abs]; linarith only [h₂,sin_sq_add_cos_sq t]) hc,?_⟩
  by_contra! h
  rw [le_antisymm h hc] at h₂
  norm_num at h₂

theorem Arg.unit (x : Arg) : 0≤x.z ∧ x.z≤1 := by
  obtain ⟨hs,hc⟩ := x.bounds
  have hh : 0<x.C+2*|x.S| := by positivity
  exact ⟨div_nonneg (by positivity) hh.le,(div_le_one hh).mpr (by linarith only [hs])⟩

theorem bern_pos {u : ℝ} (hu : 0≤u) (hv : u≤1) (i : Fin 4) : 0≤bern u i := by
  have h : 0≤1-u := sub_nonneg.mpr hv
  fin_cases i
  · exact pow_nonneg h _
  · exact mul_nonneg (mul_nonneg (by norm_num) hu) (sq_nonneg _)
  · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h
  · exact pow_nonneg hu _

theorem bern_sum (u : ℝ) : ∑i,bern u i=1 := by
  rw [Fin.sum_univ_four]
  change (1-u)^3+3*u*(1-u)^2+3*u^2*(1-u)+u^3=1
  ring

variable {t d b r s : ℕ}

theorem covers_of_rows (q : Fin t → Profile d b) (h : ∀i,(q i).Valid)
    (γ : Fin 8 → Fin t → ℝ) (hγ : ∀i k,0≤γ i k)
    {a c : ℝ} (hac : a<c) (j : Fin 8) (R : Fin 8 → Fin 4 → Fin t → Row)
    (hr : ∀x : Arg,∀z,InRows (q z) x (fun i=>R x.half i z) (bern x.z))
    (hp : ∀l i,RowPass q γ (6929/10000) (atlas j) a c r s (R l i)) :
    CoversRange (atlas j) a c := by
  apply covers_of_grid q h γ hγ hac _ (affine_atlas a c j) (r:=r) (s:=s)
  apply grid_of_rows R _ hp
  exact fun x=>⟨x.half,bern x.z,bern_pos x.unit.1 x.unit.2,bern_sum _,hr x⟩

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.covers_of_rows
