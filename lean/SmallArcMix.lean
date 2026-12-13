import SmallArcReduction
import SmallArcPayment

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc
open Current (Four)
open SectorTrial (blend ws ws_pos mix Cube symmSum mix_add swap12 swap23)

theorem exclude_weights {n : ℕ} {θ : Phase n} {P : Fin n → Point} (G : Graph n)
    (hl : IsLocalMinimum G θ) (hd : S7Explicit.mu0*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (h : Aligned P) (hp : Tracks θ P) (t : Fin 4 → Trial) (η : Fin 4 → Point → Rates)
    (a : Four) (ha : ∀i,0≤a i) (hs : 0<∑i,a i) (ht : ∀i,(t i).Good)
    (hq : ∀i,((t i).prices (η i)).Valid (boxesOf P))
    (hc : ∀U : Point,U.Valid → ws a (fun i=>(t i).debit (η i) (boxesOf P) U)≤0) :
    False := by
  have hup : integ (fun j=>(P j).D*ws a (fun i=>(t i).debit (η i) (boxesOf P) (P j)))≤0 := by
    have hh := int_le (fun j=>mul_nonpos_of_nonneg_of_nonpos
      (h.valid j).D_nonneg (hc (P j) (h.valid j)))
    simpa only [int_const h.size,mul_zero] using hh
  have hlow : (∑i,a i)*(11/1000*V P^2) ≤
      integ (fun j=>(P j).D*ws a (fun i=>(t i).debit (η i) (boxesOf P) (P j))) := by
    simp only [ws,Finset.mul_sum,int_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    simp_rw [mul_left_comm _ (a i),int_mul]
    exact mul_le_mul_of_nonneg_left ((t i).debit_bound (ht i) G hl hd h hp (hq i)) (ha i)
  have hv := h.pos
  exact (not_lt_of_ge (hlow.trans hup)) (by positivity)

theorem ws_nonpos {w : Four} (hw : ∀i,0≤w i) {f : Four} (h : ∀i,f i≤0) : ws w f≤0 :=
  Finset.sum_nonpos (fun i _=>mul_nonpos_of_nonneg_of_nonpos (hw i) (h i))

theorem mix_nonpos {w : Four} (hw : ∀i,0≤w i)
    (f : Cube 4) (h : ∀i j k,symmSum f i j k≤0) : mix w f≤0 := by
  have h1 : mix w (fun i j k=>f j k i)=mix w f :=
    (swap12 w (fun i j k=>f i k j)).trans (swap23 w f)
  have h2 : mix w (fun i j k=>f k i j)=mix w f :=
    (swap23 w (fun i j k=>f j i k)).trans (swap12 w f)
  have h3 : mix w (fun i j k=>f k j i)=mix w f :=
    (swap12 w (fun i j k=>f k i j)).trans h2
  have hh : mix w (fun i j k=>symmSum f i j k)≤0 :=
    ws_nonpos hw (fun i=>ws_nonpos hw (fun j=>ws_nonpos hw (h i j)))
  unfold symmSum at hh
  rw [mix_add,mix_add,mix_add,mix_add,mix_add,swap23 w f,swap12 w f,h1,h2,h3] at hh
  linarith only [hh]

theorem exclude_blend (C : Fin 4 → Four) (t : Fin 4 → Trial)
    (η : Fin 4 → Four → Point → Rates) (a : Four) (ha : ∀i,0<a i)
    (ht : ∀i,(t i).Good)
    (hq : ∀w : Four,(∀i,0≤w i) → ∑i,w i=1 →
      ∀i,((t i).prices (η i (blend w C))).Valid (blend w C))
    (hc : ∀w : Four,(∀i,0≤w i) → ∑i,w i=1 →
      ∀U : Point,U.Valid → ws w
        (fun i=>a i*(t i).debit (η i (blend w C)) (blend w C) U)≤0) :
    Excludes C := by
  intro n hn G hd θ j hl hj h0 D hD hu hR w hw hs hm
  obtain ⟨P,h,hp,hb⟩ := points_of_sectors hn θ j hj h0 hD hu hR
  rw [←hb] at hm
  apply exclude_weights G hl hd h hp t (fun i=>η i (blend w C)) (fun i=>w i*a i)
    (fun i=>mul_nonneg (hw i) (ha i).le) (ws_pos hw hs ha) ht
  · rw [←hm]
    exact hq w hw hs
  · rw [←hm]
    intro U hv
    simpa only [ws,mul_assoc] using hc w hw hs U hv

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.mix_nonpos
#print axioms KuramotoCore.Round12.SmallArc.exclude_blend
