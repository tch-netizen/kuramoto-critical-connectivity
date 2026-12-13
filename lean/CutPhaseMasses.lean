import CutClippedMass

open scoped BigOperators

namespace KuramotoCore.Round12.PhysicalDual

open TinyTrial

noncomputable def phaseBinCount {n m : ℕ} (label : Fin n → Fin m) (l : Fin m) : ℝ :=
  ((Finset.univ.filter (fun a => label a=l)).card : ℝ)

noncomputable def phaseSelectedSet {n m : ℕ} (label : Fin n → Fin m)
    (I : Finset (Fin m)) : Finset (Fin n) := Finset.univ.filter (fun a => label a∈I)

theorem label_grouped_sum {n m : ℕ} (label : Fin n → Fin m) (f : Phase n) :
    (∑ l,∑ a∈Finset.univ.filter (fun a => label a=l),f a)=∑ a,f a := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem label_single_kernel_sum {n m : ℕ} (label : Fin n → Fin m) (f : Fin m → ℝ) :
    (∑ a,f (label a))=∑ l,phaseBinCount label l*f l := by
  rw [← label_grouped_sum label]
  apply Finset.sum_congr rfl
  intro l _hl
  have he : (∑ a∈Finset.univ.filter (fun a => label a=l),f (label a))=
      ∑ _a∈Finset.univ.filter (fun a => label a=l),f l := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [(Finset.mem_filter.mp ha).2]
  rw [he]
  simp only [Finset.sum_const,nsmul_eq_mul,phaseBinCount]

theorem label_pair_kernel_sum {n m : ℕ} (label : Fin n → Fin m) (K : Fin m → Fin m → ℝ) :
    (∑ a,∑ b,K (label a) (label b))=
      ∑ l,∑ k,phaseBinCount label l*phaseBinCount label k*K l k := by
  have hin (a : Fin n) := label_single_kernel_sum label (fun k => K (label a) k)
  simp_rw [hin]
  rw [Finset.sum_comm]
  have hp (k : Fin m) : (∑ a,phaseBinCount label k*K (label a) k)=
      ∑ l,phaseBinCount label l*phaseBinCount label k*K l k := by
    rw [← Finset.mul_sum,label_single_kernel_sum label (fun l => K l k),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _hl
    ring
  simp_rw [hp]
  exact Finset.sum_comm

theorem selected_count_identity {n m : ℕ} (label : Fin n → Fin m) (I : Finset (Fin m)) :
    ((phaseSelectedSet label I).card : ℝ)=∑ l∈I,phaseBinCount label l := by
  have hh := label_single_kernel_sum label (fun l => if l∈I then (1 : ℝ) else 0)
  simpa [phaseSelectedSet,Finset.sum_boole,mul_ite] using hh

theorem selected_pair_kernel_sum {n m : ℕ} (label : Fin n → Fin m)
    (I : Finset (Fin m)) (K : Fin m → Fin m → ℝ) :
    (∑ a∈phaseSelectedSet label I,∑ b∈outside (phaseSelectedSet label I),K (label a) (label b))=
      ∑ l∈I,∑ k∈outside I,phaseBinCount label l*phaseBinCount label k*K l k := by
  have hh := label_pair_kernel_sum label (fun l k => if l∈I ∧ k∉I then K l k else 0)
  have hleft : (∑ a,∑ b,if label a∈I ∧ label b∉I then K (label a) (label b) else 0)=
      ∑ a∈phaseSelectedSet label I,∑ b∈outside (phaseSelectedSet label I),K (label a) (label b) := by
    have hp (a b : Fin n) : (if label a∈I ∧ label b∉I then K (label a) (label b) else 0)=
        if a∈phaseSelectedSet label I then
          (if b∈outside (phaseSelectedSet label I) then K (label a) (label b) else 0) else 0 := by
      by_cases ha : label a∈I <;> by_cases hb : label b∈I <;> simp [phaseSelectedSet,outside,ha,hb]
    simp_rw [hp]
    simp
  have hright : (∑ l,∑ k,phaseBinCount label l*phaseBinCount label k*
      (if l∈I ∧ k∉I then K l k else 0))=
      ∑ l∈I,∑ k∈outside I,phaseBinCount label l*phaseBinCount label k*K l k := by
    have hp (l k : Fin m) : phaseBinCount label l*phaseBinCount label k*(if l∈I ∧ k∉I then K l k else 0)=
        if l∈I then (if k∈outside I then phaseBinCount label l*phaseBinCount label k*K l k else 0) else 0 := by
      by_cases hl : l∈I <;> by_cases hk : k∈I <;> simp [outside,hl,hk]
    simp_rw [hp]
    simp
  rw [hleft,hright] at hh
  exact hh

/-- Phase-bin envelopes retain one common mass vector and its exact pair
products. The bins need not be atoms or have equal phase values. -/
theorem localMinimum_phase_cut_mass {n m : ℕ} (hn : 0<n) (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ) (label : Fin n → Fin m) (I : Finset (Fin m))
    (μ η ζ : ℝ) (hη : 0≤η) (hD : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1)
    (K : Fin m → Fin m → ℝ)
    (hK : ∀ a b,label a∈I→label b∉I→max (vertexKernel η ζ (θ a) (θ b)) 0≤K (label a) (label b)) :
    let x := fun l => phaseBinCount label l/(n : ℝ)
    μ*(∑ l∈I,x l)-(∑ l∈I,x l)^2≤∑ l∈I,∑ k∈outside I,x l*x k*K l k := by
  dsimp only
  let S := phaseSelectedSet label I
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hcap : (∑ a∈S,∑ b∈outside S,max (vertexKernel η ζ (θ a) (θ b)) 0)≤
      ∑ a∈S,∑ b∈outside S,K (label a) (label b) := by
    apply Finset.sum_le_sum
    intro a ha
    apply Finset.sum_le_sum
    intro b hb
    apply hK
    · exact (Finset.mem_filter.mp ha).2
    · have hh := (Finset.mem_sdiff.mp hb).2
      simpa [S,phaseSelectedSet] using hh
  rw [selected_pair_kernel_sum label I K] at hcap
  have hphys := localMinimum_cut_mass hn G h S μ η ζ hη hD
  have hh := hphys.trans (div_le_div_of_nonneg_right hcap (sq_nonneg (n : ℝ)))
  have hmass : (S.card : ℝ)/(n : ℝ)=∑ l∈I,phaseBinCount label l/(n : ℝ) := by
    rw [selected_count_identity label I,Finset.sum_div]
  have hpair : (∑ l∈I,∑ k∈outside I,phaseBinCount label l*phaseBinCount label k*K l k)/(n : ℝ)^2=
      ∑ l∈I,∑ k∈outside I,(phaseBinCount label l/(n : ℝ))*(phaseBinCount label k/(n : ℝ))*K l k := by
    simp only [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _hl
    apply Finset.sum_congr rfl
    intro k _hk
    simp only [div_eq_mul_inv, inv_pow]
    ring
  rw [hmass,hpair] at hh
  exact hh

end KuramotoCore.Round12.PhysicalDual

#print axioms KuramotoCore.Round12.PhysicalDual.localMinimum_phase_cut_mass
