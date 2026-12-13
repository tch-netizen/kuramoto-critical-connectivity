import QuarticKeys
import PhysicalDualEnvelope

open scoped BigOperators
noncomputable section
namespace KuramotoCore.Round12.Quartic
open Projective

variable {n : ℕ}

def av (f : Fin n → ℝ) : ℝ := (∑x,f x)/(n:ℝ)

theorem av_congr {f g : Fin n → ℝ} (h : ∀ i,f i=g i) : av f=av g :=
  congrArg av (funext h)

theorem av_comm (f : Fin n → Fin n → ℝ) :
    av (fun i=>av (f i))=av (fun j=>av (fun i=>f i j)) := by
  simp only [av,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem av_const (hn : 0<n) (c : ℝ) : av (n:=n) (fun _=>c)=c := by
  have h : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  simp only [av,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ h

theorem av_nonneg {f : Fin n → ℝ} (hf : ∀i,0≤f i) : 0≤av f :=
  div_nonneg (Finset.sum_nonneg (fun i _=>hf i)) (Nat.cast_nonneg _)

theorem av_abs {f : Fin n → ℝ} (hn : 0<n) (hf : ∀i,|f i|≤1) : |av f|≤1 := by
  have h1 : (0:ℝ)<n := by exact_mod_cast hn
  unfold av
  rw [abs_div,abs_of_pos h1,div_le_iff₀ h1,one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hf i))

theorem av_add (f g : Fin n → ℝ) :
    av (fun i=>f i+g i)=av f+av g := by simp only [av,Finset.sum_add_distrib,add_div]

theorem av_sub (f g : Fin n → ℝ) :
    av (fun i=>f i-g i)=av f-av g := by simp only [av,Finset.sum_sub_distrib,sub_div]

theorem av_mul (c : ℝ) (f : Fin n → ℝ) :
    av (fun i=>c*f i)=c*av f := by simp only [av,← Finset.mul_sum,mul_div_assoc]

theorem av_mul' (f : Fin n → ℝ) (c : ℝ) :
    av (fun i=>f i*c)=av f*c := by simp only [av,← Finset.sum_mul,div_mul_eq_mul_div]

theorem av_prod (f g : Fin n → ℝ) :
    av (fun i=>av (fun j=>f i*g j))=av f*av g := by simp only [av_mul,av_mul']

def wt (G : Graph n) (e : Bool) (x y : Fin n) : ℝ :=
  if e then closedEdge G x y else 1

theorem wt_symm (G : Graph n) (e : Bool) (x y : Fin n) : wt G e x y=wt G e y x := by
  simp only [wt,closedEdge_symm G x y]

theorem wt_abs (G : Graph n) (e : Bool) (x y : Fin n) : |wt G e x y|≤1 := by
  cases e
  · simp [wt]
  · exact (abs_of_nonneg (closedEdge_nonneg G x y)).le.trans (closedEdge_le_one G x y)

def value (G : Graph n) (θ : Phase n) : Key → ℝ
  | (e,a,b,c,d) => av fun z=>av fun w=>av fun x=>av fun y=>
      wt G e x y*Real.cos ((a*θ z+b*θ w+c*θ x+d*θ y)/2)

theorem value_abs (hn : 0<n) (G : Graph n) (θ : Phase n) (k : Key) :
    |value G θ k|≤1 := by
  obtain ⟨e,a,b,c,d⟩ := k
  refine av_abs hn (fun z=>av_abs hn (fun w=>av_abs hn (fun x=>av_abs hn (fun y=>?_))))
  rw [abs_mul]
  exact mul_le_one₀ (wt_abs _ _ _ _) (abs_nonneg _) (Real.abs_cos_le_one _)

theorem value_const (hn : 0<n) (G : Graph n) (θ : Phase n) :
    value G θ (false,0,0,0,0)=1 := by
  simp [value,wt,av_const hn]

end KuramotoCore.Round12.Quartic
end

#print axioms KuramotoCore.Round12.Quartic.value_abs
