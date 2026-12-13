import SectorTensor

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current

variable {m n r s : ℕ}

/-- Orbit sums of the product of a mass simplex and a deficit interval.
    Extra slots leave the pressure unchanged and permit degree elevation. -/
theorem product_positive {w : Fin m → ℝ} {v : Fin n → ℝ}
    (hw : ∀i,0≤w i) (hs : ∑i,w i=1) (hv : ∀i,0≤v i) (ht : ∑i,v i=1)
    (f : (Fin r → Fin m) → (Fin s → Fin n) → ℝ)
    (hp : ∀a b, 0<∑π : Equiv.Perm (Fin r), ∑σ : Equiv.Perm (Fin s), f (a ∘ π) (b ∘ σ)) :
    0<tensor w (fun a=>tensor v (f a)) := by
  classical
  let u := fun a b=>∑π : Equiv.Perm (Fin r),∑σ : Equiv.Perm (Fin s),f (a ∘ π) (b ∘ σ)
  have h : 0<tensor w (fun a=>tensor v (u a)) :=
    tensor_positive hw hs _ (fun a=>tensor_positive hv ht _ (hp a))
  have he (a : Fin r → Fin m) : tensor v (u a) =
      ∑π : Equiv.Perm (Fin r), ∑_σ : Equiv.Perm (Fin s), tensor v (f (a ∘ π)) := by
    unfold u
    rw [tensor_sum]
    apply Finset.sum_congr rfl
    intro π _
    rw [tensor_sum]
    apply Finset.sum_congr rfl
    intro σ _
    exact tensor_perm _ _ _
  simp_rw [he] at h
  rw [tensor_sum] at h
  by_contra! hh
  apply not_le.mpr h
  apply Finset.sum_nonpos
  intro π _
  rw [tensor_sum]
  apply Finset.sum_nonpos
  intro σ _
  exact (tensor_perm w (fun a=>tensor v (f a)) π).trans_le hh

theorem interchange (w : Fin m → ℝ) (v : Fin n → ℝ) (f : Fin m → Fin n → ℝ) :
    ws w (fun i=>ws v (f i))=ws v (fun j=>ws w (fun i=>f i j)) := by
  simp only [ws,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

theorem product_to_cube {l : ℕ} {w : Fin m → ℝ} {v : Fin n → ℝ}
    (hs : ∑i,w i=1) (ht : ∑i,v i=1) (α : Fin l → ℝ)
    (e : Fin m → Fin n → Fin l)
    (he : ∀f : Fin l → ℝ,ws α f=ws w (fun i=>ws v (fun a=>f (e i a))))
    (f : Cube l) :
    tensor w (fun a : Fin (r+3) → Fin m=>tensor v (fun b : Fin (s+3) → Fin n=>
      f (e (a 0) (b 0)) (e (a 1) (b 1)) (e (a 2) (b 2))))=mix α f := by
  have h₁ (a : Fin (r+3) → Fin m) := tensor_first_three (n:=s) ht
    (fun i j k=>f (e (a 0) i) (e (a 1) j) (e (a 2) k))
  simp_rw [h₁]
  rw [tensor_first_three (n:=r) hs
    (fun i j k=>mix v (fun a b c=>f (e i a) (e j b) (e k c)))]
  unfold mix
  simp_rw [he]
  apply congrArg (ws w)
  funext i
  rw [interchange v w]
  apply congrArg (ws w)
  funext j
  conv_rhs =>
    arg 2
    ext a
    rw [interchange v w]
  rw [interchange v w]

theorem product_test {l : ℕ} {w : Fin m → ℝ} {v : Fin n → ℝ}
    (hw : ∀i,0≤w i) (hs : ∑i,w i=1) (hv : ∀i,0≤v i) (ht : ∑i,v i=1)
    (α : Fin l → ℝ) (e : Fin m → Fin n → Fin l)
    (he : ∀f : Fin l → ℝ,ws α f=ws w (fun i=>ws v (fun a=>f (e i a))))
    (f : Cube l)
    (hp : ∀(a : Fin (r+3) → Fin m) (b : Fin (s+3) → Fin n),
      0<∑π : Equiv.Perm (Fin (r+3)),∑σ : Equiv.Perm (Fin (s+3)),
        f (e (a (π 0)) (b (σ 0))) (e (a (π 1)) (b (σ 1))) (e (a (π 2)) (b (σ 2)))) :
    0 < mix α f := by
  rw [← product_to_cube (r:=r) (s:=s) hs ht α e he f]
  exact product_positive hw hs hv ht _ hp

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.product_test
