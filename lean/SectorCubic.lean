import SectorScores

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current

variable {m d b : ℕ}

theorem ws_pos {w : Fin m → ℝ} (hw : ∀i,0≤w i) (hs : ∑i,w i=1)
    {f : Fin m → ℝ} (hf : ∀i,0<f i) : 0<ws w f := by
  have hi : ∃i,0<w i := by
    by_contra! h
    have h₀ : ∑i,w i≤0 := Finset.sum_nonpos (fun i _=>h i)
    linarith only [hs,h₀]
  obtain ⟨i,hi⟩ := hi
  exact Finset.sum_pos' (fun j _=>mul_nonneg (hw j) (hf j).le)
    ⟨i,Finset.mem_univ _,mul_pos hi (hf i)⟩

theorem ws_swap (w : Fin m → ℝ) (f : Fin m → Fin m → ℝ) :
    ws w (fun i=>ws w (f i))=ws w (fun j=>ws w (fun i=>f i j)) := by
  simp only [ws,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

abbrev Cube (m : ℕ) := Fin m → Fin m → Fin m → ℝ

def mix (w : Fin m → ℝ) (f : Cube m) := ws w (fun i=>ws w (fun j=>ws w (f i j)))

theorem swap12 (w : Fin m → ℝ) (f : Cube m) :
    mix w (fun i j k=>f j i k)=mix w f := by
  exact (ws_swap w (fun i j=>ws w (f i j))).symm

theorem swap23 (w : Fin m → ℝ) (f : Cube m) :
    mix w (fun i j k=>f i k j)=mix w f := by
  unfold mix
  apply congrArg (ws w)
  funext i
  exact (ws_swap w (f i)).symm

theorem mix_add (w : Fin m → ℝ) (f g : Cube m) :
    mix w (fun i j k=>f i j k+g i j k)=mix w f+mix w g := by
  simp only [mix,ws_add]

def symmSum (f : Cube m) (i j k : Fin m) :=
  f i j k+f i k j+f j i k+f j k i+f k i j+f k j i

theorem mix_pos {w : Fin m → ℝ} (hw : ∀i,0≤w i) (hs : ∑i,w i=1)
    (f : Cube m) (h : ∀i j k,0<symmSum f i j k) : 0 < mix w f := by
  have h₁ : mix w (fun i j k=>f j k i)=mix w f :=
    (swap12 w (fun i j k=>f i k j)).trans (swap23 w f)
  have h₂ : mix w (fun i j k=>f k i j)=mix w f :=
    (swap23 w (fun i j k=>f j i k)).trans (swap12 w f)
  have h₃ : mix w (fun i j k=>f k j i)=mix w f :=
    (swap12 w (fun i j k=>f k i j)).trans h₂
  have hh : 0 < mix w (fun i j k=>symmSum f i j k) :=
    ws_pos hw hs (fun i=>ws_pos hw hs (fun j=>ws_pos hw hs (h i j)))
  unfold symmSum at hh
  rw [mix_add,mix_add,mix_add,mix_add,mix_add,swap23 w f,swap12 w f,h₁,h₂,h₃] at hh
  linarith only [hh]

theorem represents_of_cubic (q : Fin m → Profile d b) (h : ∀i,(q i).Valid)
    {μ : ℝ} (M : Fin m → Four) (D : Fin m → ℝ)
    (hp : ∀(x : Arg) (i j k : Fin m),
      0<symmSum (fun r s t=>(q r).cross μ x (M s) (D s) (M t) (D t)) i j k)
    (w : Fin m → ℝ) (hw : ∀i,0≤w i) (hs : ∑i,w i=1) :
    Represents m d b μ (ws w D) (blend w M) := by
  apply represents_of_profiles q h w hw
  intro x
  have hh := mix_pos hw hs _ (hp x)
  unfold mix at hh
  simp_rw [score_identity _ _ _ hs] at hh
  exact hh

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.represents_of_cubic
