import ConeMoments
import EndpointDegree

noncomputable section
namespace KuramotoCore.Round12.Cone.Root
open Quartic Real

theorem broad_support {n : ℕ} (hn : 0<n) (G : Graph n)
    (hd : (6929/10000:ℝ)*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (φ : Phase n) (h : IsLocalMinimum G φ) (hns : ¬Synchronous φ)
    {X Y Z : ℝ} (hX : av (fun i=>cos (φ i))=X)
    (hY : av (fun i=>sin (φ i))=Y) (hZ : av (fun i=>cos (2*φ i))=Z) :
    X≤115/1000 ∧ X+Y≤163/1000 ∧ -(2284/10000)≤Z ∧ Z≤2284/10000 := by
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
  have h₃ : cosOrder (fun i=>2*φ i)^2≤(2284/10000*(n:ℝ))^2 := by
    linarith only [hb,sq_nonneg (sinOrder (fun i=>2*φ i))]
  refine ⟨le_of_sq_le_sq (by linarith only [ha,sq_nonneg (sinOrder φ)]) (by positivity),
    le_of_sq_le_sq ?_ (by positivity),?_,le_of_sq_le_sq h₃ (by positivity)⟩
  · linarith only [ha,sq_nonneg (cosOrder φ-sinOrder φ),sq_nonneg (n:ℝ)]
  · have hh := le_of_sq_le_sq (by rw [neg_sq]; exact h₃ :
        (-cosOrder (fun i=>2*φ i))^2≤(2284/10000*(n:ℝ))^2) (by positivity)
    linarith only [hh]

def wide (goal : Vec) :=
  frame (row5 115000 (-1000000) 0 0 0) (row5 163000 (-1000000) (-1000000) 0 0)
    (row5 228400 0 0 (-1000000) 0) (row5 228400 0 0 1000000 0) goal

def sumRows :=
  frame (row5 48000 (-1000000) 0 0 0) (row5 66500 (-1000000) (-1000000) 0 0)
    (row5 53200 (-1000000) (-600000) (-200000) 0)
    (row5 53200 (-600000) (-1000000) 200000 0) (row5 (-55000) 1000000 1000000 0 0)

end KuramotoCore.Round12.Cone.Root
end

#print axioms KuramotoCore.Round12.Cone.Root.broad_support
