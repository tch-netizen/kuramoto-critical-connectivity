import SectorCubic

noncomputable section
namespace KuramotoCore.Round12.SectorTrial

variable {m n k : ℕ}

def productWeight (w : Fin m → ℝ) (a : Fin n → Fin m) := ∏i,w (a i)

def tensor (w : Fin m → ℝ) (f : (Fin n → Fin m) → ℝ) :=
  ∑a,productWeight w a*f a

def permute (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n → Fin m) where
  toFun a := a ∘ π
  invFun a := a ∘ π.symm
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

theorem tensor_perm (w : Fin m → ℝ) (f : (Fin n → Fin m) → ℝ)
    (π : Equiv.Perm (Fin n)) : tensor w (fun a=>f (a ∘ π))=tensor w f := by
  unfold tensor
  conv_rhs => rw [←Equiv.sum_comp (permute π)]
  apply Finset.sum_congr rfl
  intro a _
  change productWeight w a*f (a ∘ π)=productWeight w (a ∘ π)*f (a ∘ π)
  exact congrArg (fun u=>u*f (a ∘ π)) (Equiv.prod_comp π (fun i=>w (a i))).symm

theorem tensor_step (w : Fin m → ℝ) (f : (Fin (n+1) → Fin m) → ℝ) :
    tensor w f=ws w (fun i=>tensor w (fun t=>f (Fin.cons i t))) := by
  unfold tensor ws productWeight
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1)=>Fin m)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (∏j : Fin (n+1),w (Fin.cons (α:=fun _ : Fin (n+1)=>Fin m) i a j))*f (Fin.cons i a)=_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,mul_assoc]

theorem tensor_const {w : Fin m → ℝ} (hw : ∑i,w i=1) (v : ℝ) :
    tensor w (fun _ : Fin n → Fin m=>v)=v := by
  induction n with
  | zero => simp [tensor,productWeight]
  | succ n ih =>
    rw [tensor_step]
    simp only [ih,ws_const hw]

theorem tensor_positive {w : Fin m → ℝ} (hw : ∀i,0≤w i) (hs : ∑i,w i=1)
    (f : (Fin n → Fin m) → ℝ) (hf : ∀a,0<f a) :
    0<tensor w f := by
  induction n with
  | zero =>
    have hu : 0<f (fun t=>Fin.elim0 t) := hf _
    simpa [tensor,productWeight] using hu
  | succ n ih =>
    rw [tensor_step]
    exact ws_pos hw hs (fun _=>ih _ (fun _=>hf _))

theorem tensor_sum {ι : Type} [Fintype ι] (w : Fin m → ℝ) (f : ι → (Fin n → Fin m) → ℝ) :
    tensor w (fun a=>∑i,f i a)=∑i,tensor w (f i) := by
  simp only [tensor,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem tensor_first_three {w : Fin m → ℝ} (hw : ∑i,w i=1) (f : Cube m) :
    tensor w (fun a : Fin (n+3) → Fin m=>f (a 0) (a 1) (a 2))=mix w f := by
  rw [tensor_step]
  simp only [Fin.cons_zero,Fin.cons_one,Fin.cons_succ]
  unfold mix
  apply congrArg (ws w)
  funext i
  rw [tensor_step]
  apply congrArg (ws w)
  funext j
  rw [tensor_step]
  apply congrArg (ws w)
  funext k
  change tensor w (fun _ : Fin n → Fin m=>f i j k)=_
  exact tensor_const hw _

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.tensor_first_three
