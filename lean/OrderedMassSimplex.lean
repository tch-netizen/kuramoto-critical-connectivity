import QuarterMomentSDP

open scoped BigOperators

noncomputable section

namespace KuramotoCore.QuarterKernel.OrderedMass

def deficitVertex (sector : Fin 3) (vertex i : Fin 4) : ℝ :=
  ![![![(0:ℝ),1/3,1/3,1/3],![0,1/2,0,1/2],![1/5,1/5,1/5,2/5],![1/4,1/4,1/4,1/4]],
    ![![0,1/3,1/3,1/3],![1/6,1/6,1/3,1/3],![1/5,1/5,1/5,2/5],![1/4,1/4,1/4,1/4]],
    ![![0,1/3,1/3,1/3],![1/6,1/6,1/3,1/3],![1/5,1/5,2/5,1/5],![1/4,1/4,1/4,1/4]]]
    sector vertex i

def massVertex (μ : ℝ) (sector : Fin 3) (vertex i : Fin 4) : ℝ :=
  1-μ-(3-4*μ)*deficitVertex sector vertex i

def Sector (sector : Fin 3) (p : Fin 4 → ℝ) : Prop :=
  ![p 0≤p 2 ∧ p 2≤p 1 ∧ p 1≤p 3,
    p 0≤p 1 ∧ p 1≤p 2 ∧ p 2≤p 3,
    p 0≤p 1 ∧ p 1≤p 3 ∧ p 3≤p 2] sector

def NeighborCaps (p : Fin 4 → ℝ) : Prop :=
  (∀ i,p i+2*p (i+1)≤1) ∧ (∀ i,p i+2*p (i+3)≤1)

def barycentric (sector : Fin 3) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![![3*(p 2-p 0),2*(p 1-p 2),5*(p 3-p 1),4*(p 0+p 1-p 3)],
    ![3*(p 1-p 0),6*(p 2-p 1),5*(p 3-p 2),4*(p 0+p 1-p 3)],
    ![3*(p 1-p 0),6*(p 3-p 1),5*(p 2-p 3),4*(p 0+p 1-p 2)]] sector

private theorem sum_four (f : Fin 4 → ℝ) :
    (∑ i,f i)=f 0+f 1+f 2+f 3 := by
  simp only [Fin.sum_univ_succ]
  change f 0+(f 1+(f 2+(f 3+0)))=f 0+f 1+f 2+f 3
  ring

theorem barycentric_sum (sector : Fin 3) (p : Fin 4 → ℝ)
    (hs : (∑ i,p i)=1) : (∑ v,barycentric sector p v)=1 := by
  rw [sum_four] at hs ⊢
  fin_cases sector
  · change (3*(p 2-p 0))+(2*(p 1-p 2))+(5*(p 3-p 1))+(4*(p 0+p 1-p 3))=1
    linarith only [hs]
  · change (3*(p 1-p 0))+(6*(p 2-p 1))+(5*(p 3-p 2))+(4*(p 0+p 1-p 3))=1
    linarith only [hs]
  · change (3*(p 1-p 0))+(6*(p 3-p 1))+(5*(p 2-p 3))+(4*(p 0+p 1-p 2))=1
    linarith only [hs]

theorem barycentric_identity (sector : Fin 3) (p : Fin 4 → ℝ) (i : Fin 4) :
    p i=∑ v,barycentric sector p v*deficitVertex sector v i := by
  rw [sum_four]
  fin_cases sector <;> fin_cases i
  · change p 0=(3*(p 2-p 0))*(0)+(2*(p 1-p 2))*(0)+(5*(p 3-p 1))*(1/5)+(4*(p 0+p 1-p 3))*(1/4)
    ring
  · change p 1=(3*(p 2-p 0))*(1/3)+(2*(p 1-p 2))*(1/2)+(5*(p 3-p 1))*(1/5)+(4*(p 0+p 1-p 3))*(1/4)
    ring
  · change p 2=(3*(p 2-p 0))*(1/3)+(2*(p 1-p 2))*(0)+(5*(p 3-p 1))*(1/5)+(4*(p 0+p 1-p 3))*(1/4)
    ring
  · change p 3=(3*(p 2-p 0))*(1/3)+(2*(p 1-p 2))*(1/2)+(5*(p 3-p 1))*(2/5)+(4*(p 0+p 1-p 3))*(1/4)
    ring
  · change p 0=(3*(p 1-p 0))*(0)+(6*(p 2-p 1))*(1/6)+(5*(p 3-p 2))*(1/5)+(4*(p 0+p 1-p 3))*(1/4)
    ring
  · change p 1=(3*(p 1-p 0))*(1/3)+(6*(p 2-p 1))*(1/6)+(5*(p 3-p 2))*(1/5)+(4*(p 0+p 1-p 3))*(1/4)
    ring
  · change p 2=(3*(p 1-p 0))*(1/3)+(6*(p 2-p 1))*(1/3)+(5*(p 3-p 2))*(1/5)+(4*(p 0+p 1-p 3))*(1/4)
    ring
  · change p 3=(3*(p 1-p 0))*(1/3)+(6*(p 2-p 1))*(1/3)+(5*(p 3-p 2))*(2/5)+(4*(p 0+p 1-p 3))*(1/4)
    ring
  · change p 0=(3*(p 1-p 0))*(0)+(6*(p 3-p 1))*(1/6)+(5*(p 2-p 3))*(1/5)+(4*(p 0+p 1-p 2))*(1/4)
    ring
  · change p 1=(3*(p 1-p 0))*(1/3)+(6*(p 3-p 1))*(1/6)+(5*(p 2-p 3))*(1/5)+(4*(p 0+p 1-p 2))*(1/4)
    ring
  · change p 2=(3*(p 1-p 0))*(1/3)+(6*(p 3-p 1))*(1/3)+(5*(p 2-p 3))*(2/5)+(4*(p 0+p 1-p 2))*(1/4)
    ring
  · change p 3=(3*(p 1-p 0))*(1/3)+(6*(p 3-p 1))*(1/3)+(5*(p 2-p 3))*(1/5)+(4*(p 0+p 1-p 2))*(1/4)
    ring

theorem barycentric_nonneg (sector : Fin 3) (p : Fin 4 → ℝ)
    (hs : (∑ i,p i)=1) (ho : Sector sector p) (hc : NeighborCaps p) :
    ∀ v,0≤barycentric sector p v := by
  rw [sum_four] at hs
  have h23 := hc.1 2
  have h32 := hc.2 3
  change p 2+2*p 3≤1 at h23
  change p 3+2*p 2≤1 at h32
  intro v
  fin_cases sector <;> fin_cases v <;> norm_num [barycentric,Sector] at ho ⊢ <;>
    obtain ⟨h1,h2,h3⟩ := ho <;> linarith only [hs,h23,h32,h1,h2,h3]

theorem exists_barycentric (sector : Fin 3) (p : Fin 4 → ℝ)
    (hs : (∑ i,p i)=1) (ho : Sector sector p) (hc : NeighborCaps p) :
    ∃ r : Fin 4 → ℝ,(∀ v,0≤r v) ∧ (∑ v,r v)=1 ∧
      ∀ i,p i=∑ v,r v*deficitVertex sector v i :=
  ⟨barycentric sector p,barycentric_nonneg sector p hs ho hc,
    barycentric_sum sector p hs,barycentric_identity sector p⟩

theorem mass_interpolation (μ : ℝ) (sector : Fin 3) (p r : Fin 4 → ℝ)
    (hr : (∑ v,r v)=1)
    (hp : ∀ i,p i=∑ v,r v*deficitVertex sector v i) (i : Fin 4) :
    1-μ-(3-4*μ)*p i=∑ v,r v*massVertex μ sector v i := by
  calc
    _ = (1-μ)*(∑ v,r v)-(3-4*μ)*(∑ v,r v*deficitVertex sector v i) := by
      rw [hr,← hp i]
      ring
    _ = _ := by
      simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro v hv
      unfold massVertex
      ring

theorem exists_mass_interpolation (μ : ℝ) (sector : Fin 3) (p : Fin 4 → ℝ)
    (hs : (∑ i,p i)=1) (ho : Sector sector p) (hc : NeighborCaps p) :
    ∃ r : Fin 4 → ℝ,(∀ v,0≤r v) ∧ (∑ v,r v)=1 ∧
      ∀ i,1-μ-(3-4*μ)*p i=∑ v,r v*massVertex μ sector v i := by
  obtain ⟨r,hr,hsum,hp⟩ := exists_barycentric sector p hs ho hc
  exact ⟨r,hr,hsum,mass_interpolation μ sector p r hsum hp⟩

theorem ordered_sector_cover (p : Fin 4 → ℝ)
    (hmin : ∀ i,p 0≤p i) (h13 : p 1≤p 3) : ∃ sector,Sector sector p := by
  by_cases h21 : p 2≤p 1
  · exact ⟨0,hmin 2,h21,h13⟩
  · by_cases h23 : p 2≤p 3
    · exact ⟨1,hmin 1,(lt_of_not_ge h21).le,h23⟩
    · exact ⟨2,hmin 1,h13,(lt_of_not_ge h23).le⟩

#print axioms barycentric_nonneg
#print axioms exists_barycentric
#print axioms exists_mass_interpolation
#print axioms ordered_sector_cover

end KuramotoCore.QuarterKernel.OrderedMass

end
