import SectorCoverage
import SectorEndpoint

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current

abbrev Nodes := Fin 4 → ℝ → Point

def CoversRange (F : Nodes) (a c : ℝ) :=
  ∀D x y z,a≤D → D≤c → Tetra (F 0 D) (F 1 D) (F 2 D) (F 3 D) x y z →
    ∃m d b : ℕ,Represents m d b (6929/10000) D (boxes x y z)

theorem CoversRange.join {F : Nodes} {a c e : ℝ}
    (h : CoversRange F a c) (g : CoversRange F c e) : CoversRange F a e := by
  intro D x y z ha he ht
  rcases le_total D c with hx|hx
  · exact h D x y z ha hx ht
  · exact g D x y z hx he ht

theorem covers_of_grid {r s t d b : ℕ}
    (q : Fin t → Profile d b) (h : ∀i,(q i).Valid)
    (γ : Fin 8 → Fin t → ℝ) (hγ : ∀i k,0≤γ i k)
    {a c : ℝ} (hac : a<c) (F : Nodes) (hf : ∀i,AffineNode a c (F i))
    (hp : GridPass q γ (6929/10000) F a c r s) :
    CoversRange F a c := by
  intro D x y z ha hc hw
  exact ⟨t,d,b,tetra_of_grid q h γ hγ _ _ _ hac F hf hp ha hc hw⟩

def atlas : Fin 8 → Nodes :=
  ![![fun _=>B,H₁,fun _=>R,E], ![fun _=>R,H₁,M,E],
    ![fun _=>B,H₂,fun _=>R,E], ![fun _=>R,H₂,M,E],
    ![fun _=>B,H₁,fun _=>S,P], ![fun _=>S,H₁,E,P],
    ![H₁,E,P,U], ![E,P,U,V]]

set_option maxHeartbeats 2400000

theorem affine_atlas (a c : ℝ) (j : Fin 8) (i : Fin 4) :
    AffineNode a c (atlas j i) := by
  have he (F : ℝ → Point) (h : F=(fun _=>B) ∨ F=(fun _=>R) ∨ F=(fun _=>S) ∨
      F=H₁ ∨ F=H₂ ∨ F=M ∨ F=E ∨ F=P ∨ F=U ∨ F=V) : AffineNode a c F := by
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      refine ⟨?_,?_,?_⟩
      all_goals
        intro u _ _
        dsimp [B,R,S,H₁,H₂,M,E,P,U,V,X₂,Y₂,Z]
        ring
  apply he
  fin_cases j <;> fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))

theorem critical_eq_of_atlas
    (small : ∀n : ℕ, 2≤n → ∀G : Graph n, S7Explicit.mu0*(n:ℝ)<(minimumDegree G:ℝ)+1 →
      ∀D x y z, D≤5/1000 → Cells D x y z → ¬Residual G D x y z)
    (large : ∀j,CoversRange (atlas j) (5/1000) (1/10)) :
    criticalConnectivity=S7Explicit.mu0 := by
  apply critical_eq_of_sector_trials small
  intro D x y z ha hc h
  rcases h with h|h|h|h|h|h|h|h
  · exact large 0 D x y z ha hc h
  · exact large 1 D x y z ha hc h
  · exact large 2 D x y z ha hc h
  · exact large 3 D x y z ha hc h
  · exact large 4 D x y z ha hc h
  · exact large 5 D x y z ha hc h
  · exact large 6 D x y z ha hc h
  · exact large 7 D x y z ha hc h

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.critical_eq_of_atlas
