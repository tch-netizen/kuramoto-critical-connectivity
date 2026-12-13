import QuarticMean

open scoped BigOperators
noncomputable section
namespace KuramotoCore.Round12.Quartic
open Projective

variable {n : ℕ}

variable (G : Graph n) (θ : Phase n)

theorem value_neg (k : Key) : value G θ (negKey k)=value G θ k := by
  obtain ⟨e,a,b,c,d⟩ := k
  simp only [negKey,value,Int.cast_neg]
  refine av_congr (fun z=>av_congr (fun w=>av_congr (fun x=>av_congr (fun y=>?_))))
  congr 1
  rw [← Real.cos_neg]
  congr 1
  ring

theorem value_left (k : Key) : value G θ (leftKey k)=value G θ k := by
  obtain ⟨e,a,b,c,d⟩ := k
  simp only [leftKey]
  split
  · rfl
  simp only [value]
  rw [av_comm]
  refine av_congr (fun z=>av_congr (fun w=>av_congr (fun x=>av_congr (fun y=>?_))))
  rw [add_comm ((b:ℝ)*θ w)]

theorem value_mid (k : Key) : value G θ (midKey k)=value G θ k := by
  obtain ⟨e,a,b,c,d⟩ := k
  simp only [midKey]
  split
  · rfl
  simp only [value]
  refine av_congr (fun z=>av_congr (fun w=>?_))
  rw [av_comm]
  refine av_congr (fun x=>av_congr (fun y=>?_))
  rw [wt_symm G e y x]
  congr 2
  ring

theorem value_cross (k : Key) : value G θ (crossKey k)=value G θ k := by
  obtain ⟨e,a,b,c,d⟩ := k
  cases e
  · simp only [crossKey,Bool.false_or]
    split
    · rfl
    simp only [value,wt,Bool.false_eq_true,↓reduceIte]
    refine av_congr (fun z=>?_ )
    rw [av_comm]
    refine av_congr (fun w=>av_congr (fun x=>av_congr (fun y=>?_)))
    congr 2
    ring
  · simp [crossKey]

theorem value_sort (k : Key) : value G θ (sortKey k)=value G θ k := by
  simp only [sortKey,value_cross,value_mid,value_left]

theorem value_norm (r : Raw) : value G θ (norm r)=value G θ (rawKey r) := by
  simp only [norm,normalize]
  split <;> simp only [value_sort,value_neg]

/-- Two other uniform vertices z,w carry the harmonic factors. Only x,y
    participate in the edge test. -/
def moment (e : Bool) (i j f : ℤ) : ℝ := value G θ (norm (e,i,j,f))

theorem av_exchange (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    av (fun z=>av (fun w=>av (fun x=>av (fun y=>F z w x y))))=
    av (fun x=>av (fun y=>av (fun z=>av (fun w=>F z w x y)))) := by
  have h₁ (z : Fin n) :
      av (fun w=>av (fun x=>av (fun y=>F z w x y)))=
      av (fun x=>av (fun y=>av (fun w=>F z w x y))) := by
    rw [av_comm]
    exact av_congr (fun x=>av_comm (fun w y=>F z w x y))
  simp_rw [h₁]
  rw [av_comm]
  exact av_congr fun x=>av_comm (fun z y=>av (fun w=>F z w x y))

theorem moment_formula (e : Bool) (i j f : ℤ) :
    moment G θ e i j f =
    av fun x=>av fun y=>wt G e x y*(av fun z=>av fun w=>
      Real.cos (i*((θ x+θ y)/2-θ z)-j*((θ x+θ y)/2-θ w)+f*((θ x-θ y)/2))) := by
  rw [moment,value_norm]
  simp only [rawKey,value,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,
    Int.cast_add,Int.cast_sub,← av_mul]
  rw [av_exchange]
  refine av_congr (fun x=>av_congr (fun y=>av_congr (fun z=>av_congr (fun w=>?_))))
  congr 2
  ring

end KuramotoCore.Round12.Quartic
end

#print axioms KuramotoCore.Round12.Quartic.moment_formula
