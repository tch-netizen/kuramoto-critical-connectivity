import CurrentPhysical

noncomputable section
namespace KuramotoCore.Round12.Current
open Real Quartic Hull

variable {n d b : ℕ}

/-- A label-conditional estimate of the gap between the demand at group
    zero and twice the available current at interface two. -/
theorem capacity (hn : 0<n) (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    {μ : ℝ} (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    {R : ℝ} (hR : av (fun i=>cos (4*θ i))=R)
    (hs : av (fun i=>sin (4*θ i))=0)
    (p Q : Fin n → Four) (A J Z : Phase n) (f : Fin n → Fin d → ℝ)
    (u : Fin n → Fin b → ℝ)
    {F : Matrix (Fin d) (Fin d) ℝ} (hF : F.PosSemidef)
    {M : Matrix (Fin b) (Fin b) ℝ} (hM : M.PosSemidef)
    {S L : ℝ} (hS : 0<S)
    (hw : ∀i,0≤wtCurrent θ p A S i)
    (hP : ∀i j,0≤pair θ p Q S Z u M i j)
    (hk : ∀i j,wtCurrent θ p A S i+wtCurrent θ p A S j+
        sin (θ i-θ j)*(J i-J j)+cos (θ i-θ j)*
          dotProduct (f i-f j) (F.mulVec (f i-f j)) ≤ 2*pair θ p Q S Z u M i j)
    (hrow : ∀i,dotProduct (Q i) (mean p)-μ*A i≤2*L*S) :
    mean p 0*(μ-mean p 0)-2*mean p 2*mean p 3 ≤ L*(1-R) := by
  have hL := lower G h hd (wtCurrent θ p A S) J f hF hw
    (fun i j=>2*pair θ p Q S Z u M i j) (fun i j=>mul_nonneg (by norm_num) (hP i j)) hk
  have hH := mean_pair θ hs p Q S Z u M hM
  have he : av (wtCurrent θ p A S)=
      2*S*mean p 0 + 2*av (fun i=>sin (2*θ i)^2*A i) := by
    have hww : wtCurrent θ p A S=fun i=>2*S*p i 0+2*(sin (2*θ i)^2*A i) := by
      funext i
      unfold wtCurrent
      ring
    rw [hww,av_add,av_mul,av_mul]
    rfl
  rw [he] at hL
  simp only [av_mul] at hL
  have hr (i : Fin n) : 0≤
      (2*L*S)*sin (2*θ i)^2 -
        (sin (2*θ i)^2*dotProduct (Q i) (mean p)-μ*(sin (2*θ i)^2*A i)) := by
    linarith only [mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg (sin (2*θ i)))]
  have ha := av_nonneg hr
  rw [av_sub,av_mul,av_sub,av_mul,mean_u_sq hn θ hR] at ha
  apply le_of_mul_le_mul_left _ hS
  linarith only [hL,hH,ha]

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.capacity
