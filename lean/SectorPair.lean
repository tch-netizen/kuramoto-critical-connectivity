import SectorRay

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current Real

def Sheet.weight (p : Sheet) (x : Ray) :=
  x.D*ws (bern x.z) (fun i=>(p.R x.half i).A)+p.c/8*dotProduct p.a (label x.k)

def Sheet.torque (p : Sheet) (x : Ray) :=
  p.G 0 0*(x.S*x.C)+x.D*ws (bern x.z) (p.T x.half)+p.c/8*p.b x.k

def Sheet.row (p : Sheet) (x : Ray) :=
  blend (bern x.z) (fun i=>(p.R x.half i).J)

def Sheet.extra (p : Sheet) (x : Ray) :=
  ws (bern x.z) (fun i=>(p.R x.half i).L)

def Sheet.pair (p : Sheet) (x y : Ray) :=
  x.D*dotProduct (p.row x) (label y.k)+y.D*dotProduct (p.row y) (label x.k)-
    2*dotProduct x.correction (p.Q.mulVec y.correction)+
    x.D*p.extra x*y.D+y.D*p.extra y*x.D+
    p.c/8*dotProduct (label x.k) (p.P.mulVec (label y.k))

def Sheet.cost (p : Sheet) (x y : Ray) :=
  p.weight x+p.weight y+(x.sn*y.cs-x.cs*y.sn)*(p.torque x-p.torque y)+
    (x.cs*y.cs+x.sn*y.sn)*dotProduct (x.energy-y.energy) (p.G.mulVec (x.energy-y.energy))

variable (p : Sheet) (x y : Arg)

theorem pair_eval : p.pair x.ray y.ray=p.profile.joint x y := by
  simp only [Sheet.pair,Sheet.row,Sheet.extra,ray_half,ray_z,ray_D,ray_correction]
  rfl

theorem cost_eval : p.cost x.ray y.ray=p.profile.w x+p.profile.w y+
    sin (x.u-y.u)*(p.profile.T x-p.profile.T y)+
    cos (x.u-y.u)*dotProduct (x.energy-y.energy) (p.G.mulVec (x.energy-y.energy)) := by
  simp only [Sheet.cost,Sheet.weight,Sheet.torque,ray_cs,ray_sn,ray_energy,
    ray_cos,ray_sin,ray_half,ray_D,ray_z,sin_sub,cos_sub]
  rfl

structure Sheet.RationalTests (p : Sheet) : Prop where
  energy : p.G.PosSemidef
  moment : (inject.conjTranspose * (p.Q*inject)).PosSemidef
  scale : 0≤p.c
  static : ∀k,0≤p.a k
  dynamic : ∀l i,0≤(p.R l i).A
  signs : ∀a b : Ray,a.inside → b.inside → 0≤p.pair a b ∧ p.cost a b≤p.pair a b

theorem Sheet.tests_of_rational {q : Sheet} (h : q.RationalTests) : q.Tests := by
  refine ⟨h.energy,h.moment,h.scale,h.static,h.dynamic,?_,?_⟩
  · intro u v
    rw [←pair_eval]
    exact (h.signs u.ray v.ray u.range v.range).1
  · intro u v
    rw [←pair_eval,←cost_eval]
    exact (h.signs u.ray v.ray u.range v.range).2

theorem covers_of_rational_tests {t r s : ℕ} (q : Fin t → Sheet) (h : ∀i,(q i).RationalTests)
    (γ : Fin 8 → Fin t → ℝ) (hγ : ∀i k,0≤γ i k)
    {a c : ℝ} (hac : a<c) (j : Fin 8)
    (hp : ∀l i,RowPass (fun k=>(q k).profile) γ (6929/10000) (atlas j) a c r s
      (fun k=>(q k).R l i)) :
    CoversRange (atlas j) a c :=
  covers_of_sheets q (fun i=>Sheet.tests_of_rational (h i)) γ hγ hac j hp

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.covers_of_rational_tests
