import SectorBernstein
import SectorSubspace

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current Real

def Arg.sign (x : Arg) : ℝ := if x.S<0 then -1 else 1

def Arg.energy (x : Arg) (i : Fin 15) : ℝ :=
  if i.val+1=x.k.val then 1
  else if i.val=3+x.k.val then x.S*x.C
  else if i.val=7+x.k.val then x.S^2
  else if i.val=11+x.k.val then x.sign*x.D
  else 0

def Arg.correction (x : Arg) (i : Fin 16) : ℝ :=
  if i.val=x.k.val then sin (4*x.u)/4
  else if i.val=4+x.half.val then x.D
  else if i.val=12+x.k.val then x.sign*x.z*x.D
  else 0

theorem correction_sum (x : Arg) :
    x.correction 0+x.correction 1+x.correction 2+x.correction 3=sin (4*x.u)/4 := by
  have h (i : Fin 16) (hi : i.val<4) :
      x.correction i=if i.val=x.k.val then sin (4*x.u)/4 else 0 := by
    simp only [Arg.correction,if_neg (show i.val≠4+x.half.val by omega),
      if_neg (show i.val≠12+x.k.val by omega)]
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]
  generalize x.k=k
  fin_cases k <;> norm_num <;> intro hh <;> exfalso <;> exact absurd hh (by decide)

structure Sheet where
  R : Fin 8 → Fin 4 → Row
  T : Fin 8 → Fin 4 → ℝ
  G : Matrix (Fin 15) (Fin 15) ℝ
  Q : Matrix (Fin 16) (Fin 16) ℝ
  c : ℝ
  a : Four
  b : Four
  P : Matrix (Fin 4) (Fin 4) ℝ

def Sheet.profile (p : Sheet) : Profile 15 16 where
  A x := ws (bern x.z) (fun i=>(p.R x.half i).A)
  T x := p.G 0 0*(x.S*x.C)+x.D*ws (bern x.z) (p.T x.half)+p.c/8*p.b x.k
  J x := blend (bern x.z) (fun i=>(p.R x.half i).J)
  L x := ws (bern x.z) (fun i=>(p.R x.half i).L)
  f := Arg.energy
  v := Arg.correction
  G := p.G
  Q := p.Q
  c := p.c
  a := p.a
  P := p.P

theorem dot_label (a : Four) (k : Fin 4) : dotProduct a (label k)=a k := by
  fin_cases k <;> norm_num [dotProduct,label,Fin.sum_univ_succ] <;> rfl

structure Sheet.Tests (p : Sheet) : Prop where
  energy : p.G.PosSemidef
  moment : (inject.conjTranspose * (p.Q*inject)).PosSemidef
  scale : 0≤p.c
  static : ∀k,0≤p.a k
  dynamic : ∀l i,0≤(p.R l i).A
  pairs : ∀x y,0≤p.profile.joint x y
  cost : ∀x y,p.profile.w x+p.profile.w y+sin (x.u-y.u)*(p.profile.T x-p.profile.T y)+
    cos (x.u-y.u)*dotProduct (x.energy-y.energy) (p.G.mulVec (x.energy-y.energy))
      ≤p.profile.joint x y

theorem Sheet.valid {p : Sheet} (h : p.Tests) : p.profile.Valid := by
  refine ⟨h.energy,profile_subspace _ _ correction_sum h.moment,?_,h.pairs,h.cost⟩
  intro x
  unfold Profile.w
  rw [dot_label]
  refine add_nonneg (mul_nonneg ?_ ?_) (mul_nonneg (div_nonneg h.scale (by norm_num)) (h.static _))
  · unfold Arg.D
    positivity
  · change 0≤∑i,bern x.z i * (p.R x.half i).A
    apply Finset.sum_nonneg
    exact fun i _=>mul_nonneg
      (bern_pos x.unit.1 x.unit.2 i) (h.dynamic x.half i)

theorem covers_of_sheets {t r s : ℕ} (p : Fin t → Sheet) (h : ∀i,(p i).Tests)
    (γ : Fin 8 → Fin t → ℝ) (hγ : ∀i k,0≤γ i k)
    {a c : ℝ} (hac : a<c) (j : Fin 8)
    (hp : ∀l i,RowPass (fun k=>(p k).profile) γ (6929/10000) (atlas j) a c r s
      (fun k=>(p k).R l i)) :
    CoversRange (atlas j) a c :=
  covers_of_rows (fun k=>(p k).profile) (fun i=>Sheet.valid (h i)) γ hγ hac j
    (fun l i k=>(p k).R l i) (fun _ _=>⟨rfl,rfl,rfl⟩) hp

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.covers_of_sheets
