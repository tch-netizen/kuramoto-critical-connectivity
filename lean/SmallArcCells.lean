import SmallArcCone
import SectorSplit
import WeakTangentBounds

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current SectorTrial
open QuarterKernel.WeakTangent (d d_box)

def N : ℝ := 3+d
def L : ℝ := 1+2*d
def ρ : ℝ := (1-d)/N
def rad : ℝ := 5*(1-d)/6+2/75
def short : ℝ := 2*(448/1000)*rad/N
def long : ℝ := 2*(57/100)*rad/N
def side : ℝ := (188/1000)/N
def depth : ℝ := (98/100)/N

theorem N_bounds : 38252/10000≤N ∧ N≤38253/10000 := by
  unfold N
  constructor <;> linarith only [d_box.1,d_box.2]

theorem N_pos : 0<N := by linarith only [N_bounds.1]

theorem rho_bounds : 0<ρ ∧ ρ<46/1000 := by
  unfold ρ
  rw [lt_div_iff₀ N_pos,div_lt_iff₀ N_pos]
  constructor <;> linarith only [N_bounds.1,d_box.1,d_box.2]

theorem short_ge : 403/10000≤short := by
  unfold short rad
  rw [le_div_iff₀ N_pos]
  linarith only [N_bounds.2,d_box.2]

theorem long_ge : 513/10000≤long := by
  unfold long rad
  rw [le_div_iff₀ N_pos]
  linarith only [N_bounds.2,d_box.2]

theorem side_ge : 49/1000≤side := by
  unfold side
  rw [le_div_iff₀ N_pos]
  linarith only [N_bounds.2]

theorem depth_ge : 255/1000≤depth := by
  unfold depth
  rw [le_div_iff₀ N_pos]
  linarith only [N_bounds.2]

def low (a : ℝ) : Point := ⟨a,0,-a⟩
def high (a : ℝ) : Point := ⟨0,a,-a⟩
def peak : Point := ⟨short,0,short⟩
def equal : Point := ⟨long/2,long/2,0⟩
def pole : Point := ⟨0,0,-depth⟩
def star : Point := low ρ

variable {x y z : ℝ}

theorem alt_cell (hx : 0≤x) (hy : 0≤y)
    (hs : z≤-(x+y)) (hf : (x+y)/(49/1000)+(-z-(x+y))/(255/1000)<1) :
    Tetra (high side) pole (low side) B x y z := by
  have hp : 0<side := by linarith only [side_ge]
  have hq : 0<depth := by linarith only [depth_ge]
  have hu : 0≤-z-(x+y) := by linarith only [hs]
  have hm := add_le_add
    (div_le_div_of_nonneg_left (add_nonneg hx hy) (by norm_num) side_ge)
    (div_le_div_of_nonneg_left hu (by norm_num) depth_ge)
  let a := y/side
  let b := (-z-(x+y))/depth
  let c := x/side
  have hr : a+b+c≤1 := by
    rw [add_div] at hm
    unfold a b c
    linarith only [hm,hf]
  have ha : a*side=y := div_mul_cancel₀ _ hp.ne'
  have hb : b*depth= -z-(x+y) := div_mul_cancel₀ _ hq.ne'
  have hc : c*side=x := div_mul_cancel₀ _ hp.ne'
  refine ⟨a,b,c,1-(a+b+c),div_nonneg hy hp.le,div_nonneg hu hq.le,
    div_nonneg hx hp.le,sub_nonneg.mpr hr,by ring,?_,?_,?_⟩
  all_goals dsimp [high,pole,low,B]; linarith only [ha,hb,hc]

theorem main_cell (hy : 0≤y) (ho : z≤x-y) (hs : -(x+y)≤z)
    (hf : |x-y+z|/2/(403/10000)+(x+y-|x-y+z|/2)/(513/10000)<1) :
    Tetra (high short) equal (low long) B x y z ∨ Tetra peak equal (low long) B x y z := by
  have hp : 0<short := by linarith only [short_ge]
  have hq : 0<long := by linarith only [long_ge]
  let A := |x-y+z|/2
  let K := (x-y-z)/2
  let T := x+y-A
  have hA : 0≤A := by unfold A; positivity
  have hK : 0≤K := by unfold K; linarith only [ho]
  have hT : K≤T := by
    unfold K T A
    rcases le_total 0 (x-y+z) with he|he
    · rw [abs_of_nonneg he]; linarith only [hy]
    · rw [abs_of_nonpos he]; linarith only [hs]
  have hm := add_le_add
    (div_le_div_of_nonneg_left hA (by norm_num) short_ge)
    (div_le_div_of_nonneg_left (hK.trans hT) (by norm_num) long_ge)
  let a := A/short
  let b := (T-K)/long
  let c := K/long
  have hw : b+c=T/long := by unfold b c; rw [←add_div,sub_add_cancel]
  have hr : a+b+c≤1 := by
    rw [add_assoc,hw]
    exact hm.trans hf.le
  have ha : a*short=A := div_mul_cancel₀ _ hp.ne'
  have hb : b*long=T-K := div_mul_cancel₀ _ hq.ne'
  have hc : c*long=K := div_mul_cancel₀ _ hq.ne'
  simp only [T,A,K] at ha hb hc
  rcases le_total 0 (x-y+z) with hh|hh
  · rw [abs_of_nonneg hh] at ha hb
    refine Or.inr ⟨a,b,c,1-(a+b+c),div_nonneg hA hp.le,div_nonneg (sub_nonneg.mpr hT) hq.le,
      div_nonneg hK hq.le,sub_nonneg.mpr hr,by ring,?_,?_,?_⟩
    all_goals dsimp [peak,equal,low,B]; linarith only [ha,hb,hc]
  · rw [abs_of_nonpos hh] at ha hb
    refine Or.inl ⟨a,b,c,1-(a+b+c),div_nonneg hA hp.le,div_nonneg (sub_nonneg.mpr hT) hq.le,
      div_nonneg hK hq.le,sub_nonneg.mpr hr,by ring,?_,?_,?_⟩
    all_goals dsimp [high,equal,low,B]; linarith only [ha,hb,hc]

theorem cells {n : ℕ} {G : Graph n} {D : ℝ} (h : Residual G D x y z)
    (hd : D≤5/1000) :
    Tetra (high side) pole (low side) B x y z ∨
    Tetra (high short) equal (low long) B x y z ∨ Tetra peak equal (low long) B x y z := by
  obtain ⟨hx,hy,ho,_⟩ := h.2.2.2
  rcases enclosures_of_small h hd with ⟨hs,hf⟩|⟨hs,hf⟩
  · exact Or.inl (alt_cell hx hy hs hf)
  · exact Or.inr (main_cell hy ho hs hf)

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.cells
