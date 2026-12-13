import SectorMixture

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current Quartic Hull Real

/-- The label is part of the argument even at sector boundaries. -/
structure Arg where
  k : Fin 4
  u : ℝ
  mem : Sector k u

def Arg.D (x : Arg) := sin (2*x.u)^2*(1/4)

/-- An angular trial independent of the graph and of the empirical weights. -/
structure Profile (d b : ℕ) where
  A : Arg → ℝ
  T : Arg → ℝ
  J : Arg → Four
  L : Arg → ℝ
  f : Arg → Fin d → ℝ
  v : Arg → Fin b → ℝ
  G : Matrix (Fin d) (Fin d) ℝ
  Q : Matrix (Fin b) (Fin b) ℝ
  c : ℝ
  a : Four
  P : Matrix (Fin 4) (Fin 4) ℝ

variable {n m d b : ℕ} (p : Profile d b)

def Profile.w (x : Arg) := x.D*p.A x+p.c/8*dotProduct p.a (label x.k)

def Profile.joint (x y : Arg) := x.D*dotProduct (p.J x) (label y.k)+
  y.D*dotProduct (p.J y) (label x.k)-2*dotProduct (p.v x) (p.Q.mulVec (p.v y))+
  x.D*p.L x*y.D+y.D*p.L y*x.D+p.c/8*dotProduct (label x.k) (p.P.mulVec (label y.k))

def Profile.score (μ D : ℝ) (M : Four) (x : Arg) :=
  D*(μ*p.A x-dotProduct (p.J x) M-D/8*p.L x)+
    p.c*(μ*dotProduct p.a M-dotProduct M (p.P.mulVec M)/2)

structure Profile.Valid : Prop where
  energy : p.G.PosSemidef
  subspace : ∃a : Fin b → ℝ, (∀x,dotProduct a (p.v x)=sin (4*x.u)) ∧
    (∀v : Fin b → ℝ,dotProduct a v=0 → 0≤dotProduct v (p.Q.mulVec v))
  weights : ∀x,0≤p.w x
  pairs : ∀x y,0≤p.joint x y
  cost : ∀x y,p.w x+p.w y+sin (x.u-y.u)*(p.T x-p.T y)+
    cos (x.u-y.u)*dotProduct (p.f x-p.f y) (p.G.mulVec (p.f x-p.f y)) ≤ p.joint x y

def Profile.restrict (φ : Fin n → Arg) : Trial n d b where
  A i := p.A (φ i)
  T i := p.T (φ i)
  J i := p.J (φ i)
  L i := p.L (φ i)
  f i := p.f (φ i)
  v i := p.v (φ i)
  G := p.G
  Q := p.Q
  c := p.c
  a := p.a
  P := p.P

theorem Profile.restrict_valid (h : p.Valid) (φ : Fin n → Arg)
    (hs : av (fun i=>sin (4*(φ i).u))=0) :
    (p.restrict φ).Valid (fun i=>(φ i).u) (fun i=>label (φ i).k) := by
  refine ⟨h.energy,?_,fun i=>h.weights (φ i),fun i j=>h.pairs (φ i) (φ j),
    fun i j=>h.cost (φ i) (φ j)⟩
  obtain ⟨a,he,hq⟩ := h.subspace
  apply hq
  unfold avg
  rw [←mean_dot]
  exact (av_congr (fun i=>he (φ i))).trans hs

theorem represents_of_profiles (q : Fin m → Profile d b) (h : ∀k,(q k).Valid)
    {μ D : ℝ} {M : Four} (w : Fin m → ℝ) (hw : ∀k,0≤w k)
    (hr : ∀x : Arg,0<∑k,w k*(q k).score μ D M x) :
    Represents m d b μ D M := by
  intro n θ j hj _ hs _
  let φ : Fin n → Arg := fun i=>⟨j i,θ i,hj i⟩
  exact ⟨fun k=>(q k).restrict φ,w,fun k=>(q k).restrict_valid (h k) φ hs,hw,
    fun i=>hr (φ i)⟩

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.represents_of_profiles
