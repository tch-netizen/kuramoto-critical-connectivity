import ConePhysical
import EndpointDegree

noncomputable section
namespace KuramotoCore.Round12.Cone
open Quartic Real

theorem broad_support {n : ℕ} (hn : 0<n) (G : Graph n)
    (hd : (700/1000:ℝ)*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (φ : Phase n) (h : IsLocalMinimum G φ) (hns : ¬Synchronous φ)
    {X Y Z : ℝ} (hX : av (fun i=>cos (φ i))=X)
    (hY : av (fun i=>sin (φ i))=Y) (hZ : av (fun i=>cos (2*φ i))=Z) :
    X≤115/1000 ∧ X+Y≤163/1000 ∧ -(2/10)≤Z ∧ Z≤2/10 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  obtain ⟨h₁,_,h₂,_⟩ := Endpoint.harmonic_bounds hn G h hns _ (by norm_num) hd
  have ha := (sqrt_le_iff.mp h₁.le).2
  change cosOrder φ/n=X at hX
  change sinOrder φ/n=Y at hY
  change cosOrder (fun i=>2*φ i)/n=Z at hZ
  rw [←hX,←hY,←hZ,←add_div,div_le_iff₀ hn',div_le_iff₀ hn',
    le_div_iff₀ hn',div_le_iff₀ hn']
  have hb := (sqrt_le_iff.mp h₂).2
  unfold orderNormSq at ha hb
  have h₃ : cosOrder (fun i=>2*φ i)^2≤(2/10*(n:ℝ))^2 := by
    linarith only [hb,sq_nonneg (sinOrder (fun i=>2*φ i))]
  refine ⟨le_of_sq_le_sq (by linarith only [ha,sq_nonneg (sinOrder φ)]) (by positivity),
    le_of_sq_le_sq ?_ (by positivity),?_,le_of_sq_le_sq h₃ (by positivity)⟩
  · linarith only [ha,sq_nonneg (cosOrder φ-sinOrder φ),sq_nonneg (n:ℝ)]
  · have hh := le_of_sq_le_sq (by rw [neg_sq]; exact h₃ :
        (-cosOrder (fun i=>2*φ i))^2≤(2/10*(n:ℝ))^2) (by positivity)
    linarith only [hh]

def row5 (a b c d e : ℤ) : Vec :=
  ![a,b,c,d,0,0,0,e,0,0,0,0,0,0,0]

theorem side5 (v : Fin 15 → ℝ) (a b c d e : ℤ) :
    side (row5 a b c d e) v=v 0*a+v 1*b+v 2*c+v 3*d+v 7*e := by
  simp [side,row5,dotProduct,Fin.sum_univ_succ]
  ring

def frame (u v w z goal : Vec) : Fin 10 → Vec :=
  ![row5 1000000 0 0 0 0,row5 0 1000000 (-1000000) 0 0,row5 0 0 1000000 0 0,
    u,v,w,z,row5 1000000 0 0 0 (-1000000),row5 (-900000) 0 0 0 1000000,goal]

def wide (goal : Vec) :=
  frame (row5 115000 (-1000000) 0 0 0) (row5 163000 (-1000000) (-1000000) 0 0)
    (row5 200000 0 0 (-1000000) 0) (row5 200000 0 0 1000000 0) goal

def sumRows :=
  frame (row5 41600 (-1000000) 0 0 0) (row5 55000 (-1000000) (-1000000) 0 0)
    (row5 44000 (-1000000) (-600000) (-200000) 0)
    (row5 44000 (-600000) (-1000000) 200000 0) (row5 (-47000) 1000000 1000000 0 0)

theorem frame_nonneg {v : Fin 15 → ℝ} (h0 : v 0=1)
    (h₂ : 0≤v 2) (h₁ : v 2≤v 1) (hl : 9/10≤v 7) (hh : v 7<1)
    {t u w z goal : Vec} (ht : 0≤side t v) (hu : 0≤side u v) (hw : 0≤side w v)
    (hz : 0≤side z v) (hg : 0≤side goal v) :
    ∀a,0≤side (frame t u w z goal a) v := by
  intro a
  fin_cases a
  · change 0≤side (row5 1000000 0 0 0 0) v
    norm_num [side5,h0]
  · change 0≤side (row5 0 1000000 (-1000000) 0 0) v
    norm_num [side5]
    linarith only [h₁]
  · change 0≤side (row5 0 0 1000000 0 0) v
    norm_num [side5]
    linarith only [h₂]
  · exact ht
  · exact hu
  · exact hw
  · exact hz
  · change 0≤side (row5 1000000 0 0 0 (-1000000)) v
    norm_num [side5,h0]
    linarith only [hh]
  · change 0≤side (row5 (-900000) 0 0 0 1000000) v
    norm_num [side5,h0]
    linarith only [hl]
  · exact hg

end KuramotoCore.Round12.Cone
end

#print axioms KuramotoCore.Round12.Cone.broad_support
#print axioms KuramotoCore.Round12.Cone.frame_nonneg
