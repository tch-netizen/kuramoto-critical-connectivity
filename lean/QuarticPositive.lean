import QuarticMean

open scoped BigOperators
noncomputable section
namespace KuramotoCore.Round12.Quartic
open Projective

variable {n : ℕ}
variable {α : Type}

def lin (w : List (α × ℤ)) (f : α → ℝ) : ℝ :=
  (w.map (fun x=>(x.2:ℝ)*f x.1)).sum

def bil (w : List (α × ℤ)) (K : α → α → ℝ) : ℝ :=
  lin w fun i=>lin w (K i)

structure Positive (K : α → α → ℝ) : Prop where
  symm : ∀ i j,K i j=K j i
  pos : ∀ w : List (α × ℤ),0≤bil w K

theorem lin_nil (f : α → ℝ) : lin [] f=0 := rfl

theorem lin_cons (p : α × ℤ) (w : List (α × ℤ)) (f : α → ℝ) :
    lin (p::w) f=(p.2:ℝ)*f p.1+lin w f := by simp [lin]

theorem lin_mul (w : List (α × ℤ)) (r : ℝ) (f : α → ℝ) :
    lin w (fun i=>r*f i)=r*lin w f := by
  induction w with
  | nil => simp [lin_nil]
  | cons p w ih => rw [lin_cons,lin_cons,ih]; ring

theorem lin_mul' (w : List (α × ℤ)) (f : α → ℝ) (r : ℝ) :
    lin w (fun i=>f i*r)=lin w f*r := by
  simp_rw [mul_comm _ r,lin_mul]

theorem lin_add (w : List (α × ℤ)) (f g : α → ℝ) :
    lin w (fun i=>f i+g i)=lin w f+lin w g := by
  induction w with
  | nil => simp [lin_nil]
  | cons p w ih => simp only [lin_cons,ih]; ring

theorem lin_sub (w : List (α × ℤ)) (f g : α → ℝ) :
    lin w (fun i=>f i-g i)=lin w f-lin w g := by
  induction w with
  | nil => simp [lin_nil]
  | cons p w ih => simp only [lin_cons,ih]; ring

theorem lin_av (w : List (α × ℤ)) (f : α → Fin n → ℝ) :
    lin w (fun i=>av (f i))=av (fun z=>lin w (fun i=>f i z)) := by
  induction w with
  | nil => simp [lin_nil,av]
  | cons p w ih =>
    simp only [lin_cons,ih,av_add,av_mul]

theorem bil_formula (w : List (α × ℤ)) (K : α → α → ℝ) :
    bil w K=(w.map (fun x=>(w.map (fun y=>(x.2:ℝ)*(y.2:ℝ)*K x.1 y.1)).sum)).sum := by
  unfold bil
  conv_lhs => unfold lin
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  have h := lin_mul w (x.2:ℝ) (K x.1)
  simpa only [lin,mul_assoc,mul_left_comm] using h.symm

theorem pos_rank (f : α → ℝ) : Positive (fun i j=>f i*f j) := by
  refine ⟨fun i j=>mul_comm _ _,fun w=>?_⟩
  simp only [bil,lin_mul,lin_mul']
  exact mul_self_nonneg _

theorem Positive.add {K L : α → α → ℝ} (hK : Positive K) (hL : Positive L) :
    Positive (fun i j=>K i j+L i j) := by
  refine ⟨fun i j=>by rw [hK.symm i j,hL.symm i j],fun w=>?_⟩
  simp only [bil,lin_add]
  exact add_nonneg (hK.pos w) (hL.pos w)

theorem Positive.mul {K : α → α → ℝ} (hK : Positive K) {c : ℝ} (hc : 0≤c) :
    Positive (fun i j=>c*K i j) := by
  refine ⟨fun i j=>by rw [hK.symm i j],fun w=>?_⟩
  simp only [bil,lin_mul]
  exact mul_nonneg hc (hK.pos w)

theorem pos_av (K : Fin n → α → α → ℝ) (hK : ∀x,Positive (K x)) :
    Positive (fun i j=>av fun x=>K x i j) := by
  refine ⟨fun i j=>av_congr (fun x=>(hK x).symm i j),fun w=>?_⟩
  simp only [bil,lin_av]
  exact av_nonneg (fun x=>(hK x).pos w)

theorem pos_congr {K L : α → α → ℝ} (hL : Positive L)
    (h : ∀i j,K i j=L i j) : Positive K := (funext (fun i=>funext (h i)) : K=L).symm ▸ hL

end KuramotoCore.Round12.Quartic
end

#print axioms KuramotoCore.Round12.Quartic.pos_av
