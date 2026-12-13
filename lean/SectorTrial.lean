import CurrentReduction

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current Quartic Real Hull

variable {n m d b : ℕ}

def avg (v : Fin n → Fin m → ℝ) (k : Fin m) := av (fun i=>v i k)

theorem avg_bilinear (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin n → Fin m → ℝ) :
    av (fun i=>av (fun j=>dotProduct (v i) (A.mulVec (v j)))) =
      dotProduct (avg v) (A.mulVec (avg v)) := by
  have hh (i : Fin n) : av (fun j=>dotProduct (v i) (A.mulVec (v j))) =
      dotProduct (A.mulVec (avg v)) (v i) := by
    rw [mean_dot,dotProduct_comm (A.mulVec (avg v))]
    apply congrArg (dotProduct (v i))
    funext k
    exact mean_dot (A k) v
  simp_rw [hh]
  rw [mean_dot,dotProduct_comm]
  rfl

def density (θ : Phase n) (i : Fin n) := sin (2*θ i)^2*(1/4)

theorem density_average (hn : 0<n) (θ : Phase n) {D : ℝ}
    (h : av (fun i=>cos (4*θ i))=1-D) : av (density θ)=D/8 := by
  unfold density
  rw [av_mul',mean_u_sq hn θ h]
  ring

/-- Values of a single trial on the finite vertex set. The static part
    has scale c/8. The scalar correction L is charged against D/8. -/
structure Trial (n d b : ℕ) where
  A : Phase n
  T : Phase n
  J : Fin n → Four
  L : Phase n
  f : Fin n → Fin d → ℝ
  v : Fin n → Fin b → ℝ
  G : Matrix (Fin d) (Fin d) ℝ
  Q : Matrix (Fin b) (Fin b) ℝ
  c : ℝ
  a : Four
  P : Matrix (Fin 4) (Fin 4) ℝ

variable (t : Trial n d b) (θ : Phase n) (p : Fin n → Four)

def Trial.w (i : Fin n) := density θ i*t.A i+t.c/8*dotProduct t.a (p i)

def Trial.joint (i j : Fin n) := density θ i*dotProduct (t.J i) (p j)+
  density θ j*dotProduct (t.J j) (p i)-
  2*dotProduct (t.v i) (t.Q.mulVec (t.v j))+
  density θ i*t.L i*density θ j+density θ j*t.L j*density θ i+
  t.c/8*dotProduct (p i) (t.P.mulVec (p j))

structure Trial.Valid : Prop where
  energy : t.G.PosSemidef
  moment : 0≤dotProduct (avg t.v) (t.Q.mulVec (avg t.v))
  weights : ∀i,0≤t.w θ p i
  pairs : ∀i j,0≤t.joint θ p i j
  cost : ∀i j,t.w θ p i+t.w θ p j+sin (θ i-θ j)*(t.T i-t.T j)+
    cos (θ i-θ j)*dotProduct (t.f i-t.f j) (t.G.mulVec (t.f i-t.f j)) ≤ t.joint θ p i j

def Trial.score (μ D : ℝ) (M : Four) (i : Fin n) :=
  D*(μ*t.A i-dotProduct (t.J i) M-D/8*t.L i)+
    t.c*(μ*dotProduct t.a M-dotProduct M (t.P.mulVec M)/2)

theorem joint_mean :
    av (fun i=>av (t.joint θ p i))=
      2*av (fun i=>density θ i*dotProduct (t.J i) (avg p))-
      2*dotProduct (avg t.v) (t.Q.mulVec (avg t.v))+
      2*av (fun i=>density θ i*t.L i)*av (density θ)+
      t.c/8*dotProduct (avg p) (t.P.mulVec (avg p)) := by
  have h₁ := av_comm (fun i j=>density θ j*dotProduct (t.J j) (p i))
  have h₂ := av_comm (fun i j=>density θ j*t.L j*density θ i)
  have h₃ (i : Fin n) : av (fun j=>density θ i*dotProduct (t.J i) (p j)) =
      density θ i*dotProduct (t.J i) (avg p) := by
    rw [av_mul,mean_dot]
    rfl
  unfold Trial.joint
  simp only [av_sub,av_add]
  rw [h₁,h₂]
  simp_rw [h₃]
  simp only [av_mul,avg_bilinear,av_mul']
  ring

theorem score_nonpos (G : Graph n) (hl : IsLocalMinimum G θ)
    {μ D : ℝ} (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (he : av (density θ)=D/8) (hD : 0≤D) (ht : t.Valid θ p) :
    av (fun i=>density θ i*t.score μ D (avg p) i)≤0 := by
  have hw : av (t.w θ p)=av (fun i=>density θ i*t.A i)+t.c/8*dotProduct t.a (avg p) := by
    unfold Trial.w
    rw [av_add,av_mul,mean_dot]
    rfl
  have h := Current.lower G hl hd (t.w θ p) t.T t.f ht.energy ht.weights
    (t.joint θ p) ht.pairs ht.cost
  rw [hw,joint_mean,he] at h
  have ha := mul_le_mul_of_nonneg_left h hD
  have hb := mul_nonneg hD ht.moment
  have hrow (i : Fin n) : density θ i*t.score μ D (avg p) i=
      D*μ*(density θ i*t.A i)-D*(density θ i*dotProduct (t.J i) (avg p))-
      D*(D/8)*(density θ i*t.L i)+density θ i*
        (t.c*(μ*dotProduct t.a (avg p)-dotProduct (avg p) (t.P.mulVec (avg p))/2)) := by
    unfold Trial.score
    ring
  simp_rw [hrow,av_add,av_sub]
  rw [av_mul,av_mul,av_mul,av_mul',he]
  linarith only [ha,hb]

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.score_nonpos
