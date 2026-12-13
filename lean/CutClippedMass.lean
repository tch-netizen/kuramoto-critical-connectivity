import VertexClippedDual
import QuarterTrimError

open scoped BigOperators

namespace KuramotoCore.Round12.PhysicalDual

open Projective TinyTrial

theorem cut_filtered_identity {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (S : Finset (Fin n))
    (f : Fin n → Fin n → ℝ) :
    (∑ a∈S,∑ b∈outside S,edge G a b*f a b)=
      ∑ a,∑ b,if a∈S ∧ b∉S ∧ G.Adj a b then f a b else 0 := by
  classical
  symm
  have hp (a b : Fin n) : (if a∈S ∧ b∉S ∧ G.Adj a b then f a b else 0)=
      if a∈S then (if b∈outside S then edge G a b*f a b else 0) else 0 := by
    by_cases ha : a∈S <;> by_cases hb : b∈S <;> by_cases he : G.Adj a b <;>
      simp [ha,hb,he,outside,edge]
  simp_rw [hp]
  simp

theorem cut_closed_edges_eq {n : ℕ} (G : Graph n) (S : Finset (Fin n))
    (a : Fin n) (ha : a∈S) :
    (∑ b∈outside S,Projective.closedEdge G a b)=∑ b∈outside S,edge G a b := by
  apply Finset.sum_congr rfl
  intro b hb
  have hnb := (Finset.mem_sdiff.mp hb).2
  have hne : a≠b := by intro he; subst b; exact hnb ha
  simp [Projective.closedEdge,hne]

theorem cut_degree_capacity {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (D : ℝ) (hD : ∀ a,D≤(G.degree a : ℝ)+1) :
    D*(S.card : ℝ)-(S.card : ℝ)^2≤∑ a∈S,∑ b∈outside S,edge G a b := by
  have hrow (a : Fin n) (ha : a∈S) : D-(S.card : ℝ)≤∑ b∈outside S,edge G a b := by
    have he := sum_main_add_outside S (fun b => Projective.closedEdge G a b)
    rw [sum_closedEdge_eq_degree,cut_closed_edges_eq G S a ha] at he
    have hc := closedEdge_capacity G S a
    linarith only [he,hc,hD a]
  have hs := Finset.sum_le_sum (fun a ha => hrow a ha)
  simp only [Finset.sum_const,nsmul_eq_mul] at hs
  nlinarith only [hs]

/-- An arbitrary cut carries its own force and stability constraints. The
result is a quadratic inequality in the shared phase masses, not a free pair lift. -/
theorem localMinimum_cut_clipped {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ) (S : Finset (Fin n))
    (D η ζ : ℝ) (hη : 0≤η) (hD : ∀ a,D≤(G.degree a : ℝ)+1) :
    D*(S.card : ℝ)-(S.card : ℝ)^2≤
      ∑ a∈S,∑ b∈outside S,max (vertexKernel η ζ (θ a) (θ b)) 0 := by
  have hcut := localMinimum_cut_conditions G h S
  have hf : (∑ a∈S,∑ b∈outside S,edge G a b*Real.sin (θ a-θ b))=0 := by
    rw [cut_filtered_identity]
    convert hcut.1 using 1
    unfold cutSin
    apply Finset.sum_congr rfl
    intro a _ha
    apply Finset.sum_congr rfl
    intro b _hb
    by_cases hh : a∈S ∧ b∉S ∧ G.Adj a b <;> simp [hh]
  have hc : 0≤∑ a∈S,∑ b∈outside S,edge G a b*Real.cos (θ a-θ b) := by
    rw [cut_filtered_identity]
    convert hcut.2 using 1
    unfold cutCos
    apply Finset.sum_congr rfl
    intro a _ha
    apply Finset.sum_congr rfl
    intro b _hb
    by_cases hh : a∈S ∧ b∉S ∧ G.Adj a b <;> simp [hh]
  have he : (∑ a∈S,∑ b∈outside S,edge G a b*vertexKernel η ζ (θ a) (θ b))=
      (∑ a∈S,∑ b∈outside S,edge G a b)+
        η*(∑ a∈S,∑ b∈outside S,edge G a b*Real.cos (θ a-θ b)) := by
    have hp (a b : Fin n) : edge G a b*vertexKernel η ζ (θ a) (θ b)=
        edge G a b+η*(edge G a b*Real.cos (θ a-θ b))+ζ*(edge G a b*Real.sin (θ a-θ b)) := by
      unfold vertexKernel
      ring
    simp_rw [hp,Finset.sum_add_distrib,← Finset.mul_sum,hf,mul_zero,add_zero]
  have hcap : (∑ a∈S,∑ b∈outside S,edge G a b*vertexKernel η ζ (θ a) (θ b))≤
      ∑ a∈S,∑ b∈outside S,max (vertexKernel η ζ (θ a) (θ b)) 0 := by
    apply Finset.sum_le_sum
    intro a _ha
    apply Finset.sum_le_sum
    intro b _hb
    exact edge_capacity_majorant _ _ _ (edge_nonneg G a b) (edge_le_one G a b)
      (le_max_right _ _) (le_max_left _ _)
  rw [he] at hcap
  have hdeg := cut_degree_capacity G S D hD
  nlinarith only [hdeg,hcap,mul_nonneg hη hc]

theorem localMinimum_cut_mass {n : ℕ} (hn : 0<n) (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ) (S : Finset (Fin n))
    (μ η ζ : ℝ) (hη : 0≤η) (hD : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1) :
    μ*((S.card : ℝ)/(n : ℝ))-((S.card : ℝ)/(n : ℝ))^2≤
      (∑ a∈S,∑ b∈outside S,max (vertexKernel η ζ (θ a) (θ b)) 0)/(n : ℝ)^2 := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hh := div_le_div_of_nonneg_right (localMinimum_cut_clipped G h S (μ*(n : ℝ)) η ζ hη hD)
    (sq_nonneg (n : ℝ))
  have he : ((μ*(n : ℝ))*(S.card : ℝ)-(S.card : ℝ)^2)/(n : ℝ)^2=
      μ*((S.card : ℝ)/(n : ℝ))-((S.card : ℝ)/(n : ℝ))^2 := by
    field_simp
    ring
  rw [he] at hh
  exact hh

end KuramotoCore.Round12.PhysicalDual

#print axioms KuramotoCore.Round12.PhysicalDual.localMinimum_cut_clipped
#print axioms KuramotoCore.Round12.PhysicalDual.localMinimum_cut_mass
