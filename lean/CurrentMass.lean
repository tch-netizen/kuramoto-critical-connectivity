import CurrentLabels
import CurrentInequality

noncomputable section
namespace KuramotoCore.Round12.Current
open Real QuarterSupport Quartic Hull
variable {n : ℕ}

def label (k l : Fin 4) : ℝ := ![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]] k l

private theorem lc (k : Fin 4) : label k 2=![0,0,1,0] k := by
  fin_cases k <;> rfl

private theorem ld (k : Fin 4) : label k 3=![0,0,0,1] k := by
  fin_cases k <;> rfl

def mass (j : Fin n → Fin 4) := mean (fun i=>label (j i))

theorem label_mean (j : Fin n → Fin 4) :
    av (fun i=>quarterCos (j i))=mass j 0-mass j 2 ∧
    av (fun i=>quarterSin (j i))=mass j 1-mass j 3 ∧
    av (fun i=>alt (j i))=mass j 0-mass j 1+mass j 2-mass j 3 := by
  have h₁ (k : Fin 4) : quarterCos k=label k 0-label k 2 := by
    simp only [lc,ld] 
    fin_cases k <;> norm_num [label,quarterCos]
  have h₂ (k : Fin 4) : quarterSin k=label k 1-label k 3 := by
    simp only [lc,ld] 
    fin_cases k <;> norm_num [label,quarterSin]
  have h₃ (k : Fin 4) : alt k=label k 0-label k 1+label k 2-label k 3 := by
    simp only [lc,ld] 
    fin_cases k <;> norm_num [label,alt]
  simp only [h₁,h₂,h₃,av_add,av_sub,mean,mass,and_self]

theorem total_mass (hn : 0<n) (j : Fin n → Fin 4) :
    mass j 0+mass j 1+mass j 2+mass j 3=1 := by
  have he (k : Fin 4) : label k 0+label k 1+label k 2+label k 3=1 := by
    simp only [lc,ld] 
    fin_cases k <;> norm_num [label]
  unfold mass mean
  simp_rw [←av_add,he]
  exact av_const hn 1

theorem avg_err (f g u : Phase n) (h : ∀i,|f i-g i|≤u i) :
    |av f| ≤ |av g| + av u := by
  have h₁ := av_nonneg (fun i=>sub_nonneg.mpr (abs_le.mp (h i)).2)
  have h₂ := av_nonneg (fun i=>show 0≤u i+(f i-g i) by
    linarith only [(abs_le.mp (h i)).1])
  rw [av_sub,av_sub] at h₁
  rw [av_add,av_sub] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂,neg_le_abs (av g)],by linarith only [h₁,le_abs_self (av g)]⟩

theorem label_caps (hn : 0<n) (θ : Phase n) (j : Fin n → Fin 4)
    (m : Fin n → ℤ) (t : Phase n)
    (hθ : ∀i,θ i=angle (j i)+t i+2*π*(m i:ℝ))
    (ht : ∀i,|t i|≤π/4)
    (h₁ : orderNormSq θ≤2353/1000000*(n:ℝ)^2)
    (h₂ : |av (fun i=>cos (2*θ i))|≤2284/10000)
    (h₄ : 995/1000≤av (fun i=>cos (4*θ i))) :
    |mass j 0-mass j 2|≤75/1000 ∧
    |mass j 1-mass j 3|≤75/1000 ∧
    |mass j 0-mass j 1+mass j 2-mass j 3|≤234/1000 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have he (i : Fin n) := label_error (j i) (m i) (hθ i) (ht i)
  have hx := avg_err _ _ _ (fun i=>(he i).1)
  have hy := avg_err _ _ _ (fun i=>(he i).2.1)
  have hz := avg_err _ _ _ (fun i=>(he i).2.2)
  obtain ⟨hm₁,hm₂,hm₃⟩ := label_mean j
  have hu := mean_u_sq hn θ rfl
  rw [hm₁,av_add,av_const hn,av_mul,hu] at hx
  rw [hm₂,av_add,av_const hn,av_mul,hu] at hy
  rw [hm₃,hu] at hz
  have hX : |av (fun i=>cos (θ i))|≤4851/100000 := by
    change |cosOrder θ/(n:ℝ)|≤_
    rw [abs_div,abs_of_pos hn',div_le_iff₀ hn']
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    unfold orderNormSq at h₁
    linarith only [h₁,sq_nonneg (sinOrder θ),sq_nonneg (n:ℝ)]
  have hY : |av (fun i=>sin (θ i))|≤4851/100000 := by
    change |sinOrder θ/(n:ℝ)|≤_
    rw [abs_div,abs_of_pos hn',div_le_iff₀ hn']
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    unfold orderNormSq at h₁
    linarith only [h₁,sq_nonneg (cosOrder θ),sq_nonneg (n:ℝ)]
  exact ⟨by linarith only [hx,hX,h₄],by linarith only [hy,hY,h₄],by linarith only [hz,h₂,h₄]⟩

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.label_caps
