import RayRowPacked

namespace KuramotoCore.Round12.Rays.RowCheck

variable {n m r s : ℕ}

def count (v : Fin n → Fin m) (x : Fin m) := ∑i,if v i=x then 1 else 0
def key (v : Fin n → Fin 4) (u : Fin m → Fin 2) :=
  (∑i,label (v i)) + ∑i,altitude (u i)

theorem count_sum (v : Fin n → Fin m) : ∑x,count v x=n := by
  unfold count
  rw [Finset.sum_comm]
  simp

theorem count_card (v : Fin n → Fin m) (x : Fin m) :
    Fintype.card {i // v i=x}=count v x := by
  rw [Fintype.card_subtype]
  simp [count]

theorem key_eq (v : Fin n → Fin 4) (u : Fin m → Fin 2) :
    key v u=count v 1+5*count v 2+25*count v 3+101*count u 1 := by
  have hl : ∀x : Fin 4,label x=(if x=1 then 1 else 0)+5*(if x=2 then 1 else 0)+
      25*(if x=3 then 1 else 0) := by decide
  have hu : ∀x : Fin 2,altitude x=101*(if x=1 then 1 else 0) := by decide
  simp only [key,count,hl,hu,Finset.sum_add_distrib,Finset.mul_sum]

theorem key_lt (hr : r≤1) (hs : s≤2) (v : Fin (r+3) → Fin 4) (u : Fin (s+3) → Fin 2) :
    key v u<625 := by
  have hv := count_sum v
  have hu := count_sum u
  rw [Fin.sum_univ_four] at hv
  rw [Fin.sum_univ_two] at hu
  rw [key_eq]
  omega

theorem count_class {v w : Fin n → Fin m} (h : ∀x,count v x=count w x) :
    ∃π : Equiv.Perm (Fin n),v=w ∘ π := by
  let e (x : Fin m) : {i // v i=x} ≃ {i // w i=x} :=
    Fintype.equivOfCardEq (by rw [count_card,count_card,h])
  refine ⟨(Equiv.sigmaFiberEquiv v).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv w)),?_⟩
  funext i
  exact (e (v i) ⟨i,rfl⟩).property.symm

theorem key_class (hr : r≤1)
    {v w : Fin (r+3) → Fin 4} {u z : Fin m → Fin 2} (h : key v u=key w z) :
    (∃π : Equiv.Perm (Fin (r+3)),v=w ∘ π) ∧ (∃σ : Equiv.Perm (Fin m),u=z ∘ σ) := by
  have hv := count_sum v
  have hw := count_sum w
  have hu := count_sum u
  have hz := count_sum z
  rw [Fin.sum_univ_four] at hv hw
  rw [Fin.sum_univ_two] at hu hz
  rw [key_eq,key_eq] at h
  have h1 : count u 1=count z 1 := by omega
  have h2 : count v 1=count w 1 := by omega
  have h3 : count v 2=count w 2 := by omega
  constructor <;> apply count_class <;> intro x <;> fin_cases x <;> simp only [Fin.reduceFinMk] <;> omega

theorem key_perm (v : Fin n → Fin 4) (u : Fin m → Fin 2)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)) :
    key (v ∘ π) (u ∘ σ)=key v u := by
  unfold key
  exact congrArg₂ (·+·) (Equiv.sum_comp π (fun i=>label (v i)))
    (Equiv.sum_comp σ (fun i=>altitude (u i)))

end KuramotoCore.Round12.Rays.RowCheck

#print axioms KuramotoCore.Round12.Rays.RowCheck.key_class
