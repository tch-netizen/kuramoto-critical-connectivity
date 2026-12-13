import FourQuarterRepair

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

/-- The finite-index repair is invariant under the choice of vertex labels. -/
theorem typed_four_quarter_repair (A : Fin 4 → Type) [∀ j,Fintype (A j)]
    (hA : ∀ j,0<Fintype.card (A j))
    (T η : ℝ) (hT : 0<T) (hη : 0≤η) (hsmall : 9600*η≤1)
    (hsize : ∀ j,T/16≤(Fintype.card (A j) : ℝ) ∧ (Fintype.card (A j) : ℝ)≤T)
    (W : (j : Fin 4) → A j → A (j+1) → ℝ)
    (hW0 : ∀ j i k,0≤W j i k) (hW1 : ∀ j i k,W j i k≤1)
    (hrow : ∀ j i,(5/8 : ℝ)*(Fintype.card (A (j+1)) : ℝ)≤∑ k,W j i k)
    (hcol : ∀ j k,(5/8 : ℝ)*(Fintype.card (A j) : ℝ)≤∑ i,W j i k)
    (p q : (j : Fin 4) → A j → ℝ)
    (hp : ∀ j i,p j i=∑ k,W j i k)
    (hq : ∀ j k,q (j+1) k=∑ i,W j i k)
    (hnear : ∀ j i,|p j i-q j i|≤η*T) :
    ∃ (F : ℝ) (t : (j : Fin 4) → A j → ℝ)
      (V : (j : Fin 4) → A j → A (j+1) → ℝ),
      (∀ j,(∑ i,t j i)=F) ∧
      (∀ j i k,0≤V j i k ∧ V j i k≤W j i k ∧ (1-9600*η)*W j i k≤V j i k) ∧
      (∀ j i,(∑ k,V j i k)=(1-4800*η)*t j i) ∧
      (∀ j k,(∑ i,V j i k)=(1-4800*η)*t (j+1) k) := by
  classical
  let N := fun j => Fintype.card (A j)
  let e : (j : Fin 4) → Fin (N j) ≃ A j := fun j => (Fintype.equivFin (A j)).symm
  let W' := fun j i k => W j (e j i) (e (j+1) k)
  let p' := fun j i => p j (e j i)
  let q' := fun j i => q j (e j i)
  have hs (j : Fin 4) (f : A j → ℝ) : (∑ i,f (e j i))=∑ a,f a := (e j).sum_comp f
  have hrow' : ∀ j i,(5/8 : ℝ)*(N (j+1) : ℝ)≤∑ k,W' j i k := by
    intro j i
    dsimp [W']
    rw [hs]
    exact hrow j (e j i)
  have hcol' : ∀ j k,(5/8 : ℝ)*(N j : ℝ)≤∑ i,W' j i k := by
    intro j k
    dsimp [W']
    rw [hs j (fun i => W j i (e (j+1) k))]
    exact hcol j (e (j+1) k)
  have hp' : ∀ j i,p' j i=∑ k,W' j i k := by
    intro j i
    dsimp [p',W']
    rw [hs]
    exact hp j (e j i)
  have hq' : ∀ j k,q' (j+1) k=∑ i,W' j i k := by
    intro j k
    dsimp [q',W']
    rw [hs j (fun i => W j i (e (j+1) k))]
    exact hq j (e (j+1) k)
  obtain ⟨F,t,V,ht,hV,hr,hc⟩ := four_quarter_repair N hA T η hT hη hsmall hsize W'
    (fun j i k => hW0 j (e j i) (e (j+1) k))
    (fun j i k => hW1 j (e j i) (e (j+1) k)) hrow' hcol' p' q' hp' hq'
    (fun j i => hnear j (e j i))
  refine ⟨F,(fun j i => t j ((e j).symm i)),
    (fun j i k => V j ((e j).symm i) ((e (j+1)).symm k)),?_,?_,?_,?_⟩
  · intro j
    rw [(e j).symm.sum_comp]
    exact ht j
  · intro j i k
    simpa only [W',Equiv.apply_symm_apply] using hV j ((e j).symm i) ((e (j+1)).symm k)
  · intro j i
    rw [(e (j+1)).symm.sum_comp]
    exact hr j ((e j).symm i)
  · intro j k
    change (∑ i,V j ((e j).symm i) ((e (j+1)).symm k))=_
    rw [(e j).symm.sum_comp (fun i => V j i ((e (j+1)).symm k))]
    exact hc j ((e (j+1)).symm k)

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.typed_four_quarter_repair
