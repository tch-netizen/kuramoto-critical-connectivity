import Hull6975Defs
import HullBridgeOrientation

namespace KuramotoCore.Round12.Hull
open Real Quartic
variable {n : ℕ}

theorem sync_closed_6975_of_projected (hn : 0<n) (G : Graph n)
    (hd : (6975/10000:ℝ)*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    {θ : Phase n} (h : IsLocalMinimum G θ)
    (A B : Data) (hA : A.Valid) (hB : B.Valid) (hr : Bridge.Rows plan6975 A B)
    (hp : ∀ φ : Phase n, IsLocalMinimum G φ → ¬ Synchronous φ → ∀ X Y Z R : ℝ,
      av (fun i=>cos (φ i))=X → av (fun i=>sin (φ i))=Y →
      av (fun i=>cos (2*φ i))=Z → av (fun i=>cos (4*φ i))=R →
      av (fun i=>sin (4*φ i))=0 → 9/10≤R → R<1 → 0≤Y → Y≤X →
      X≤442/10000*(1-15/10*(1-R)) ∧ X+Y≤5/100*(1-11/10*(1-R)) ∧
      X+6/10*Y+2/10*Z≤48/1000*(1-133/100*(1-R)) ∧
      Y+6/10*X-2/10*Z≤48/1000*(1-133/100*(1-R))) :
    Synchronous θ := by
  have hμ : plan6975.μ=6975/10000 := by norm_num [Bridge.Plan.μ,plan6975]
  refine Bridge.sync_closed_of_projected hn G plan6975 (by rw [hμ]; norm_num)
    weight6975_nonneg ?_ (by rw [hμ]; exact hd) h A B hA hB hr ?_
  · intro t ht ht'
    norm_num [Bridge.cap,Bridge.line,plan6975]
    constructor
    · linarith only [ht']
    constructor
    · linarith only [ht,ht']
    constructor <;> linarith only [ht,ht']
  · intro φ hφ hns X Y Z R hx hy hz hR hs h₁ h₂ h₃ h₄
    obtain ⟨a,b,c,d⟩ := hp φ hφ hns X Y Z R hx hy hz hR hs h₁ h₂ h₃ h₄
    norm_num [Bridge.cap,Bridge.line,plan6975]
    exact ⟨by linarith only [a],by linarith only [b],by linarith only [c],by linarith only [d]⟩

#print axioms sync_closed_6975_of_projected

end KuramotoCore.Round12.Hull
