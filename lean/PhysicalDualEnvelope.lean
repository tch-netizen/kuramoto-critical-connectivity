import ProjectiveGraphWeights

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.PhysicalDual

open Projective

def kernel {n m : ℕ} (θ a f : Phase n) (v : Fin m → Phase n)
    (i j : Fin n) : ℝ :=
  a i+a j+(f i-f j)*Real.sin (θ i-θ j)+
    ∑ k,Real.cos (θ i-θ j)*(v k i-v k j)^2

theorem closed_degree_pair_sum {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (a : Phase n) :
    (∑ i,∑ j,closedEdge G i j*(a i+a j))=
      2*∑ i,a i*((G.degree i:ℝ)+1) := by
  have hs : (∑ i,∑ j,closedEdge G i j*a j)=
      ∑ i,∑ j,closedEdge G i j*a i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [closedEdge_symm G j i]
  have hr (i : Fin n) : (∑ j,closedEdge G i j*a i)=a i*((G.degree i:ℝ)+1) := by
    rw [← Finset.sum_mul,sum_closedEdge_eq_degree]
    ring
  calc
    _ = (∑ i,∑ j,closedEdge G i j*a i)+(∑ i,∑ j,closedEdge G i j*a j) := by
      simp only [mul_add,Finset.sum_add_distrib]
    _ = _ := by rw [hs]; simp_rw [hr]; ring

theorem closed_force_cancellation {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (f : Phase n) :
    (∑ i,∑ j,closedEdge G i j*((f i-f j)*Real.sin (θ i-θ j)))=0 := by
  rw [closedEdge_sum_eq_edge G _ (by intro i; simp)]
  simpa only [mul_assoc] using localMinimum_ordered_cancellation G h f

theorem closed_trial_sum {n : ℕ} (G : Graph n) (θ v : Phase n) :
    (∑ i,∑ j,closedEdge G i j*(Real.cos (θ i-θ j)*(v i-v j)^2))=
      2*hessianForm G θ v := by
  rw [closedEdge_sum_eq_edge G _ (by intro i; simp)]
  simpa only [mul_assoc] using TinyTrial.ordered_hessian_eq G θ v

theorem closed_trial_family_sum {n m : ℕ} (G : Graph n) (θ : Phase n)
    (v : Fin m → Phase n) :
    (∑ i,∑ j,closedEdge G i j*(∑ k,Real.cos (θ i-θ j)*(v k i-v k j)^2))=
      2*∑ k,hessianForm G θ (v k) := by
  simp only [Finset.mul_sum]
  have hswap : (∑ i,∑ j,∑ k,closedEdge G i j*(Real.cos (θ i-θ j)*(v k i-v k j)^2))=
      ∑ k,∑ i,∑ j,closedEdge G i j*(Real.cos (θ i-θ j)*(v k i-v k j)^2) := by
    calc
      _ = ∑ i,∑ k,∑ j,closedEdge G i j*(Real.cos (θ i-θ j)*(v k i-v k j)^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  rw [hswap]
  simp_rw [closed_trial_sum]

/-- A single shared edge kernel retains degree, stationarity, and every
chosen physical Hessian test before applying any capacity majorant. -/
theorem localMinimum_kernel_sum {n m : ℕ} (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ) (a f : Phase n) (v : Fin m → Phase n) :
    (∑ i,∑ j,closedEdge G i j*kernel θ a f v i j)=
      2*(∑ i,a i*((G.degree i:ℝ)+1))+2*∑ k,hessianForm G θ (v k) := by
  calc
    _ = (∑ i,∑ j,closedEdge G i j*(a i+a j))+
        (∑ i,∑ j,closedEdge G i j*((f i-f j)*Real.sin (θ i-θ j)))+
        (∑ i,∑ j,closedEdge G i j*(∑ k,Real.cos (θ i-θ j)*(v k i-v k j)^2)) := by
      simp only [kernel,mul_add,Finset.sum_add_distrib]
    _ = _ := by
      rw [closed_degree_pair_sum,closed_force_cancellation G h,closed_trial_family_sum]
      ring

theorem edge_capacity_majorant (p K M : ℝ) (hp0 : 0≤p) (hp1 : p≤1)
    (hM : 0≤M) (hKM : K≤M) : p*K≤M := by
  calc
    p*K ≤ p*M := mul_le_mul_of_nonneg_left hKM hp0
    _ ≤ M := by nlinarith only [mul_le_mul_of_nonneg_right hp1 hM]

/-- An arbitrary nonnegative edgewise upper envelope gives a necessary
inequality for an actual local minimum, with closed-degree normalization. -/
theorem localMinimum_dual_envelope {n m : ℕ} (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ) (a f : Phase n) (v : Fin m → Phase n)
    (d : ℝ) (ha : ∀ i,0≤a i) (hd : ∀ i,d≤(G.degree i:ℝ)+1)
    (M : Fin n → Fin n → ℝ) (hM : ∀ i j,0≤M i j)
    (hKM : ∀ i j,kernel θ a f v i j≤M i j) :
    2*d*(∑ i,a i)≤∑ i,∑ j,M i j := by
  have hdegree : d*(∑ i,a i)≤∑ i,a i*((G.degree i:ℝ)+1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    nlinarith only [mul_le_mul_of_nonneg_left (hd i) (ha i)]
  have hh : 0≤∑ k,hessianForm G θ (v k) :=
    Finset.sum_nonneg (fun k _ => localMinimum_hessian_nonneg G h (v k))
  have hcap : (∑ i,∑ j,closedEdge G i j*kernel θ a f v i j)≤∑ i,∑ j,M i j := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact edge_capacity_majorant _ _ _ (closedEdge_nonneg G i j)
      (closedEdge_le_one G i j) (hM i j) (hKM i j)
  rw [localMinimum_kernel_sum G h] at hcap
  nlinarith only [hdegree,hh,hcap]

theorem localMinimum_clipped_kernel {n m : ℕ} (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ) (a f : Phase n) (v : Fin m → Phase n)
    (d : ℝ) (ha : ∀ i,0≤a i) (hd : ∀ i,d≤(G.degree i:ℝ)+1) :
    2*d*(∑ i,a i)≤∑ i,∑ j,max (kernel θ a f v i j) 0 := by
  exact localMinimum_dual_envelope G h a f v d ha hd
    (fun i j => max (kernel θ a f v i j) 0)
    (fun _ _ => le_max_right _ _) (fun _ _ => le_max_left _ _)

theorem localMinimum_connectivity_envelope {n m : ℕ} (hn : 2≤n)
    (G : Graph n) [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ)
    (μ : ℝ) (hμ : μ≤1) (hG : μ≤connectivity G)
    (a f : Phase n) (v : Fin m → Phase n) (ha : ∀ i,0≤a i)
    (M : Fin n → Fin n → ℝ) (hM : ∀ i j,0≤M i j)
    (hKM : ∀ i j,kernel θ a f v i j≤M i j) :
    2*μ*(n:ℝ)*(∑ i,a i)≤∑ i,∑ j,M i j := by
  have hh := localMinimum_dual_envelope G h a f v (μ*(n:ℝ)) ha
    (closed_degree_of_connectivity hn G μ hμ hG) M hM hKM
  nlinarith only [hh]

end KuramotoCore.Round12.PhysicalDual

end

#print axioms KuramotoCore.Round12.PhysicalDual.localMinimum_kernel_sum
#print axioms KuramotoCore.Round12.PhysicalDual.localMinimum_dual_envelope
#print axioms KuramotoCore.Round12.PhysicalDual.localMinimum_clipped_kernel
#print axioms KuramotoCore.Round12.PhysicalDual.localMinimum_connectivity_envelope
