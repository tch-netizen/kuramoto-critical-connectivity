import HullPhysical

noncomputable section
namespace KuramotoCore.Round12.Current
open Real Quartic Hull PhysicalDual
variable {n d b : ℕ}

/-- An angular certificate may choose different fields on the two sides
    of a quarter boundary. Only the inequalities on the actual vertices
    enter the averaging argument. -/
theorem lower (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    {μ : ℝ} (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (w J : Phase n) (f : Fin n → Fin d → ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef)
    (hw : ∀i,0≤w i) (P : Fin n → Fin n → ℝ) (hP : ∀i j,0≤P i j)
    (hk : ∀i j,w i+w j+sin (θ i-θ j)*(J i-J j)+
      cos (θ i-θ j)*dotProduct (f i-f j) (Q.mulVec (f i-f j)) ≤ P i j) :
    2*μ*av w≤av (fun i=>av (P i)) := by
  classical
  have hm (i : Fin n) : μ*(n:ℝ)≤(G.degree i:ℝ)+1 := by
    have hh : minimumDegree G≤G.degree i := G.minDegree_le_degree i
    exact hd.trans (add_le_add_right (by exact_mod_cast hh : (minimumDegree G:ℝ)≤(G.degree i:ℝ)) 1)
  obtain ⟨F,hF⟩ := gram_form hQ
  let V := fun k : Fin d => fun i => F.mulVec (f i) k
  have hk' (i j : Fin n) : kernel θ w J V i j ≤ P i j := by
    apply le_trans _ (hk i j)
    unfold kernel V
    rw [hF,← Finset.mul_sum,mul_comm (sin (θ i-θ j))]
  have hh := localMinimum_dual_envelope G h w J V (μ*(n:ℝ)) hw hm P hP hk'
  simp only [av,← Finset.sum_div]
  convert div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh (Nat.cast_nonneg n))
    (Nat.cast_nonneg n) using 1
  by_cases hn : n=0
  · simp [hn]
  · have hn' : (n:ℝ)≠0 := by exact_mod_cast hn
    field_simp
    ring

abbrev Four := Fin 4 → ℝ

def mean (p : Fin n → Four) (j : Fin 4) := av (fun i=>p i j)

def wtCurrent (θ : Phase n) (p : Fin n → Four) (A : Phase n) (S : ℝ) (i : Fin n) :=
  2*S*p i 0+2*sin (2*θ i)^2*A i

def lead (θ : Phase n) (p Q : Fin n → Four) (i j : Fin n) :=
  sin (2*θ i)^2 * dotProduct (Q i) (p j)

def pair (θ : Phase n) (p Q : Fin n → Four) (S : ℝ) (Z : Phase n)
    (u : Fin n → Fin b → ℝ) (M : Matrix (Fin b) (Fin b) ℝ) (i j : Fin n) :=
  2*S*(p i 0*p j 0+p i 2*p j 3+p i 3*p j 2)+
    lead θ p Q i j+lead θ p Q j i+
    (sin (4*θ i)*Z j+Z i*sin (4*θ j))-
    dotProduct (u i) (M.mulVec (u j))

theorem mean_pair (θ : Phase n) (hs : av (fun i=>sin (4*θ i))=0)
    (p Q : Fin n → Four) (S : ℝ) (Z : Phase n)
    (u : Fin n → Fin b → ℝ) (M : Matrix (Fin b) (Fin b) ℝ) (hM : M.PosSemidef) :
    av (fun i=>av (fun j=>pair θ p Q S Z u M i j)) ≤
      2*S*(mean p 0^2+2*mean p 2*mean p 3)+
        2*av (fun i=>sin (2*θ i)^2*dotProduct (Q i) (mean p)) := by
  have hl (i : Fin n) : av (fun j=>lead θ p Q i j) =
      sin (2*θ i)^2*dotProduct (Q i) (mean p) := by
    unfold lead mean
    rw [av_mul,mean_dot]
  have hr := av_comm (fun i j=>lead θ p Q j i)
  simp only [pair,av_sub,av_add]
  rw [hr]
  simp_rw [hl]
  simp only [mean,av_add,av_mul,av_mul',hs]
  linarith only [mean_bil M u hM]

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.lower
#print axioms KuramotoCore.Round12.Current.mean_pair
