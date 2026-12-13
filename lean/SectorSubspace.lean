import SectorProfile

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current Real

theorem restricted_form {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ)
    (h : (A.conjTranspose * (Q*A)).PosSemidef)
    {v : Fin n → ℝ} (hv : ∃u,A.mulVec u=v) : 0≤dotProduct v (Q.mulVec v) := by
  obtain ⟨u,rfl⟩ := hv
  obtain ⟨F,hF⟩ := Hull.gram_form h
  have hh := hF u 0
  rw [sub_zero,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_conjTranspose] at hh
  simp only [star_trivial] at hh
  rw [hh]
  exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)

def faceNormal : Fin 16 → ℝ := ![4,4,4,4,0,0,0,0,0,0,0,0,0,0,0,0]

def inject : Matrix (Fin 16) (Fin 15) ℝ :=
  let e : Fin 15 → Fin 15 → ℝ := fun i=>Pi.single i 1
  Matrix.of ![e 0,e 1,e 2,-e 0-e 1-e 2,e 3,e 4,e 5,e 6,e 7,e 8,e 9,e 10,e 11,e 12,e 13,e 14]

theorem normal_dot (v : Fin 16 → ℝ) :
    dotProduct faceNormal v=4*(v 0+v 1+v 2+v 3) := by
  simp [faceNormal,dotProduct,Fin.sum_univ_succ]
  ring

theorem inject_range {v : Fin 16 → ℝ} (h : dotProduct faceNormal v=0) :
    ∃u,inject.mulVec u=v := by
  rw [normal_dot] at h
  let u : Fin 15 → ℝ :=
    ![v 0,v 1,v 2,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15]
  refine ⟨u,?_⟩
  funext i
  have he (k : Fin 15) : dotProduct (Pi.single k (1:ℝ)) u=u k := by
    simp
  fin_cases i <;>
    simp [Matrix.mulVec,inject,sub_dotProduct,neg_dotProduct,he]
  all_goals try rfl
  change dotProduct (-Pi.single 0 (1:ℝ)-Pi.single 1 1-Pi.single 2 1) u=v 3
  rw [sub_dotProduct,sub_dotProduct,neg_dotProduct,he,he,he]
  change -v 0-v 1-v 2=v 3
  linarith only [h]

theorem profile_subspace (v : Arg → Fin 16 → ℝ) (Q : Matrix (Fin 16) (Fin 16) ℝ)
    (hv : ∀x,v x 0+v x 1+v x 2+v x 3=sin (4*x.u)/4)
    (hq : (inject.conjTranspose * (Q*inject)).PosSemidef) :
    ∃a : Fin 16 → ℝ, (∀x,dotProduct a (v x)=sin (4*x.u)) ∧
      (∀w : Fin 16 → ℝ,dotProduct a w=0 → 0≤dotProduct w (Q.mulVec w)) := by
  refine ⟨faceNormal,fun x=>?_,fun w hw=>restricted_form Q inject hq (inject_range hw)⟩
  rw [normal_dot,hv]
  ring

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.profile_subspace
