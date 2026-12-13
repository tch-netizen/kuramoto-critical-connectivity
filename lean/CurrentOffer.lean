import CurrentMass
import CurrentBootstrap
import HullPairs

noncomputable section
namespace KuramotoCore.Round12.Current
open Real Hull Quartic

structure Offer where
  S : ℤ
  h : ℤ
  A : Fin 4 → Fin 15 → ℤ
  H : Fin 4 → Fin 15 → ℤ
  Q : Fin 4 → Fin 4 → Fin 15 → ℤ
  Z : Fin 15 → ℤ
  G : Fin 6 → Fin 6 → ℤ
  M : Fin 7 → Fin 7 → ℤ

def small (x : ℝ) : Fin 6 → ℝ :=
  ![cos x,sin x,cos (2*x),sin (2*x),cos (3*x),sin (3*x)]

def full (x : ℝ) : Fin 7 → ℝ :=
  ![1,cos x,sin x,cos (2*x),sin (2*x),cos (3*x),sin (3*x)]

def eval (z : Fin 15 → ℤ) (x : ℝ) := dotProduct (b7 x) (fun i=>(z i:ℝ))

def Offer.w (p : Offer) (k : Fin 4) (x : ℝ) :=
  2*(p.S:ℝ)*label k 0+2*sin (2*x)^2*eval (p.A k) x

def Offer.J (p : Offer) (k : Fin 4) (x : ℝ) :=
  2*(p.S:ℝ)*(label k 0+2*label k 3)+p.h*sin (4*x)+4*sin (2*x)^2*eval (p.H k) x

def Offer.q (p : Offer) (k : Fin 4) (x : ℝ) (l : Fin 4) := eval (p.Q k l) x

def Offer.z (p : Offer) (x : ℝ) := sin (2*x)*eval p.Z x

def Offer.P (p : Offer) (k l : Fin 4) (x y : ℝ) :=
  2*(2*(p.S:ℝ)*(label k 0*label l 0+label k 2*label l 3+label k 3*label l 2)+
    sin (2*x)^2*dotProduct (p.q k x) (label l)+
    sin (2*y)^2*dotProduct (p.q l y) (label k)+
    (sin (4*x)*p.z y+p.z x*sin (4*y))-
    sin (2*x)*sin (2*y)*dotProduct (full x) ((castEntries p.M).mulVec (full y)))

def Offer.K (p : Offer) (k l : Fin 4) (x y : ℝ) :=
  p.w k x+p.w l y+sin (x-y)*(p.J k x-p.J l y)+
    cos (x-y)*dotProduct (small x-small y) ((castEntries p.G).mulVec (small x-small y))

def Sector (k : Fin 4) (x : ℝ) :=
  ∃t : ℝ, ∃m : ℤ, x=QuarterSupport.angle k+t+2*π*(m:ℝ) ∧ |t|≤π/4

structure Offer.Valid (p : Offer) : Prop where
  pos : 0<p.S
  gram : (castEntries p.G).PosSemidef
  moment : (castEntries p.M).PosSemidef
  degree : ∀k x,Sector k x → 0≤p.w k x
  nonneg : ∀k l x y,Sector k x → Sector l y → 0≤p.P k l x y
  maj : ∀k l x y,Sector k x → Sector l y → p.K k l x y≤p.P k l x y

theorem apply_offer {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    {μ : ℝ} (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    {R : ℝ} (hR : av (fun i=>cos (4*θ i))=R)
    (hs : av (fun i=>sin (4*θ i))=0)
    (j : Fin n → Fin 4) (hj : ∀i,Sector (j i) (θ i))
    (p : Offer) (hp : p.Valid) {L : ℝ}
    (hrow : ∀k x,Sector k x →
      dotProduct (p.q k x) (mass j)-μ*eval (p.A k) x≤2*L*p.S) :
    mass j 0*(μ-mass j 0)-2*mass j 2*mass j 3≤L*(1-R) := by
  let u := fun i=>sin (2*θ i) • full (θ i)
  have he (i l : Fin n) : p.P (j i) (j l) (θ i) (θ l)=
      2*pair θ (fun r=>label (j r)) (fun r=>p.q (j r) (θ r)) p.S
        (fun r=>p.z (θ r)) u (castEntries p.M) i l := by
    unfold Offer.P pair lead u
    simp only [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  refine capacity hn G h hd hR hs (fun i=>label (j i)) (fun i=>p.q (j i) (θ i))
    (fun i=>eval (p.A (j i)) (θ i)) (fun i=>p.J (j i) (θ i)) (fun i=>p.z (θ i))
    (fun i=>small (θ i)) u hp.gram hp.moment (by exact_mod_cast hp.pos : 0<(p.S:ℝ))
    (fun i=>hp.degree _ _ (hj i)) ?_ ?_ (fun i=>hrow _ _ (hj i))
  · intro i l
    have hb := hp.nonneg _ _ _ _ (hj i) (hj l)
    rw [he] at hb
    exact nonneg_of_mul_nonneg_right hb (by norm_num)
  · intro i l
    rw [←he]
    exact hp.maj _ _ _ _ (hj i) (hj l)

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.apply_offer
