import OrderedMassSimplex

open scoped BigOperators

noncomputable section

namespace KuramotoCore.QuarterKernel.OrderedMass

def deficit (μ : ℝ) (X : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (1-μ-X i)/(3-4*μ)

private theorem sum_four_coords (f : Fin 4 → ℝ) :
    (∑ i,f i)=f 0+f 1+f 2+f 3 := by
  simp only [Fin.sum_univ_succ]
  change f 0+(f 1+(f 2+(f 3+0)))=f 0+f 1+f 2+f 3
  ring

theorem deficit_sum (μ : ℝ) (X : Fin 4 → ℝ) (hμ : μ<3/4)
    (hs : (∑ i,X i)=1) : (∑ i,deficit μ X i)=1 := by
  rw [sum_four_coords] at hs ⊢
  have hA : 0<3-4*μ := by linarith only [hμ]
  have hn : (1-μ-X 0)+(1-μ-X 1)+(1-μ-X 2)+(1-μ-X 3)=3-4*μ := by
    linarith only [hs]
  unfold deficit
  rw [← add_div,← add_div,← add_div,hn]
  exact div_self hA.ne'

theorem deficit_nonneg (μ : ℝ) (X : Fin 4 → ℝ) (hμ : μ<3/4)
    (hc : ∀ i,X i≤1-μ) : ∀ i,0≤deficit μ X i := by
  intro i
  exact div_nonneg (by linarith only [hc i]) (by linarith only [hμ])

theorem deficit_neighbor (μ : ℝ) (X : Fin 4 → ℝ) (hμ : μ<3/4)
    (i j : Fin 4) (hij : μ≤X i+2*X j) :
    deficit μ X i+2*deficit μ X j≤1 := by
  have hA : 0<3-4*μ := by linarith only [hμ]
  have hh : ((1-μ-X i)+2*(1-μ-X j))/(3-4*μ)≤1 := by
    apply (div_le_iff₀ hA).mpr
    linarith only [hij]
  convert hh using 1
  unfold deficit
  ring

theorem deficit_neighbor_caps (μ : ℝ) (X : Fin 4 → ℝ) (hμ : μ<3/4)
    (hn1 : ∀ i,μ≤X i+2*X (i+1)) (hn3 : ∀ i,μ≤X i+2*X (i+3)) :
    NeighborCaps (deficit μ X) :=
  ⟨fun i => deficit_neighbor μ X hμ i (i+1) (hn1 i),
    fun i => deficit_neighbor μ X hμ i (i+3) (hn3 i)⟩

theorem deficit_reconstruct (μ : ℝ) (X : Fin 4 → ℝ) (hμ : μ<3/4) (i : Fin 4) :
    1-μ-(3-4*μ)*deficit μ X i=X i := by
  have hA : 3-4*μ≠0 := ne_of_gt (by linarith only [hμ])
  unfold deficit
  field_simp [hA]

theorem deficit_order_reverse (μ : ℝ) (X : Fin 4 → ℝ) (hμ : μ<3/4)
    (i j : Fin 4) (hij : X j≤X i) : deficit μ X i≤deficit μ X j := by
  apply div_le_div_of_nonneg_right _ (by linarith only [hμ])
  linarith only [hij]

/-- The ordered physical mass domain is covered by three exact tetrahedra.
The common-flow inequalities may be retained separately in later certificates. -/
theorem ordered_mass_interpolation (μ : ℝ) (X : Fin 4 → ℝ) (hμ : μ<3/4)
    (hs : (∑ i,X i)=1) (hmax : ∀ i,X i≤X 0) (h13 : X 3≤X 1)
    (hn1 : ∀ i,μ≤X i+2*X (i+1)) (hn3 : ∀ i,μ≤X i+2*X (i+3)) :
    ∃ (sector : Fin 3) (r : Fin 4 → ℝ),(∀ v,0≤r v) ∧ (∑ v,r v)=1 ∧
      ∀ i,X i=∑ v,r v*massVertex μ sector v i := by
  let p := deficit μ X
  have hpmin (i : Fin 4) : p 0≤p i := deficit_order_reverse μ X hμ 0 i (hmax i)
  have hp13 : p 1≤p 3 := deficit_order_reverse μ X hμ 1 3 h13
  obtain ⟨sector,ho⟩ := ordered_sector_cover p hpmin hp13
  obtain ⟨r,hr,hsum,hrep⟩ := exists_mass_interpolation μ sector p
    (deficit_sum μ X hμ hs) ho (deficit_neighbor_caps μ X hμ hn1 hn3)
  refine ⟨sector,r,hr,hsum,?_⟩
  intro i
  simpa only [p,deficit_reconstruct μ X hμ i] using hrep i

end KuramotoCore.QuarterKernel.OrderedMass

end

#print axioms KuramotoCore.QuarterKernel.OrderedMass.deficit_neighbor_caps
#print axioms KuramotoCore.QuarterKernel.OrderedMass.ordered_mass_interpolation
