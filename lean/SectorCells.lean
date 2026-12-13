import CurrentReduced

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

def Tetra (p q r s : Point) (x y z : ℝ) :=
  ∃a b c d : ℝ, 0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧ a+b+c+d=1 ∧
    x=a*p.x+b*q.x+c*r.x+d*s.x ∧
    y=a*p.y+b*q.y+c*r.y+d*s.y ∧
    z=a*p.z+b*q.z+c*r.z+d*s.z

def B : Point := ⟨0,0,0⟩
def H₁ (D : ℝ) : Point := ⟨0,Y₂ D,-Y₂ D⟩
def H₂ (D : ℝ) : Point := ⟨Y₂ D,0,Y₂ D⟩
def M (D : ℝ) : Point := ⟨X₂ D/2,X₂ D/2,0⟩
def E (D : ℝ) : Point := ⟨X₂ D,0,-X₂ D⟩
def P (D : ℝ) : Point := ⟨0,0,-Z D⟩
def U (D : ℝ) : Point := ⟨0,Y₂ D,-Z D⟩
def V (D : ℝ) : Point := ⟨X₂ D,0,-Z D⟩

def Cells (D x y z : ℝ) :=
  Tetra B (H₁ D) (M D) (E D) x y z ∨
  Tetra B (H₂ D) (M D) (E D) x y z ∨
  Tetra B (H₁ D) (E D) (P D) x y z ∨
  Tetra (H₁ D) (E D) (P D) (U D) x y z ∨
  Tetra (E D) (P D) (U D) (V D) x y z

variable {D x y z : ℝ}

theorem central_cells (hd : 0≤D) (hy : 0≤y) (ho : z≤x-y)
    (hs : -(x+y)≤z) (hf : |x-y+z|/2/Y₂ D+(x+y-|x-y+z|/2)/X₂ D<1) :
    Cells D x y z := by
  have hX : 0<X₂ D := by unfold X₂; positivity
  have hY : 0<Y₂ D := by unfold Y₂; positivity
  let A := |x-y+z|/2
  let K := (x-y-z)/2
  let T := x+y-A
  have ha : 0≤A := by unfold A; positivity
  have hk : 0≤K := by unfold K; linarith only [ho]
  have ht : K≤T := by
    unfold K T A
    rcases le_total 0 (x-y+z) with he|he
    · rw [abs_of_nonneg he]; linarith only [hy]
    · rw [abs_of_nonpos he]; linarith only [hs]
  let b := A/Y₂ D
  let c := (T-K)/X₂ D
  let d := K/X₂ D
  have hb : 0≤b := div_nonneg ha hY.le
  have hc : 0≤c := div_nonneg (sub_nonneg.mpr ht) hX.le
  have hd' : 0≤d := div_nonneg hk hX.le
  have hw : c+d=T/X₂ D := by unfold c d; rw [←add_div,sub_add_cancel]
  have ht' : b+T/X₂ D<1 := hf
  have he : 0≤1-b-c-d := by linarith only [hw,ht']
  have hb' : b*Y₂ D=A := div_mul_cancel₀ _ hY.ne'
  have hc' : c*X₂ D=T-K := div_mul_cancel₀ _ hX.ne'
  have hd'' : d*X₂ D=K := div_mul_cancel₀ _ hX.ne'
  simp only [T,A,K] at hb' hc' hd''
  rcases le_total 0 (x-y+z) with hh|hh
  · rw [abs_of_nonneg hh] at hb' hc'
    refine Or.inr (Or.inl ⟨_,_,_,_,he,hb,hc,hd',by ring,?_,?_,?_⟩)
    all_goals dsimp [B,H₂,M,E]; linarith only [hb',hc',hd'']
  · rw [abs_of_nonpos hh] at hb' hc'
    refine Or.inl ⟨_,_,_,_,he,hb,hc,hd',by ring,?_,?_,?_⟩
    all_goals dsimp [B,H₁,M,E]; linarith only [hb',hc',hd'']

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.central_cells
