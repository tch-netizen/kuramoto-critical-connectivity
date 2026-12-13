import HullMeans
import HullSpectral

noncomputable section
namespace KuramotoCore.Round12.Hull
open Quartic Real

variable {n : ℕ}

theorem mean_kernel (hn : 0<n) (θ : Phase n) {R : ℝ}
    (hR : av (fun i=>cos (4*θ i))=R)
    (hs : av (fun i=>sin (4*θ i))=0)
    (D : Data) :
    av (fun i=>av (fun j=>D.P (θ i) (θ j))) =
    2*av (fun i=>av (fun j=>head D (θ i) (θ j)))-
    2*av (fun i=>av (fun j=>body D (θ i) (θ j)))+2*D.s*((1-R)/2)^2 := by
  have hP (x y : ℝ) : D.P x y=head D x y+head D y x-2*body D x y+2*D.s*free x y := by
    unfold Data.P head body free
    ring
  simp_rw [hP,av_add,av_sub,av_add,av_mul]
  rw [av_comm (fun i j=>head D (θ j) (θ i)),mean_free hn θ hR hs]
  ring

theorem mean_strict (hn : 0<n) (θ : Phase n) {R : ℝ}
    (hR : av (fun i=>cos (4*θ i))=R) (hRlt : R<1)
    (g : ℝ → ℝ) (hg : ∀x,0<g x) :
    0<av (fun i=>sin (2*θ i)^2*g (θ i)) := by
  have hp : ∃ i,0<sin (2*θ i)^2 := by
    by_contra! hall
    have hu : av (fun i=>sin (2*θ i)^2)≤0 :=
      div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos (fun i _=>hall i)) (Nat.cast_nonneg _)
    rw [mean_u_sq hn θ hR] at hu
    linarith only [hu,hRlt]
  obtain ⟨i,hi⟩ := hp
  apply div_pos _ (by exact_mod_cast hn : (0:ℝ)<n)
  apply Finset.sum_pos'
  · exact fun j _=>mul_nonneg (sq_nonneg _) (hg _).le
  · exact ⟨i,Finset.mem_univ _,mul_pos hi (hg _)⟩

theorem exclude (hn : 0<n) (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    {μ X Y Z R : ℝ} (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (hX : av (fun i=>cos (θ i))=X)
    (hY : av (fun i=>sin (θ i))=Y)
    (hZ : av (fun i=>cos (2*θ i))=Z)
    (hR : av (fun i=>cos (4*θ i))=R)
    (hs : av (fun i=>sin (4*θ i))=0)
    (hRlt : R<1) (D : Data) (hD : D.Valid) (hr : ∀x,0<D.row μ X Y Z R x) : False := by
  have hlo := physical_lower G h hd D hD
  rw [mean_kernel hn θ hR hs] at hlo
  have hrow := mean_strict hn θ hR hRlt _ hr
  have he (i : Fin n) :
      sin (2*θ i)^2*D.row μ X Y Z R (θ i) =
      μ*(sin (2*θ i)^2*D.A (θ i))-av (fun j=>head D (θ i) (θ j))-
        (D.s*(1-R)/2)*sin (2*θ i)^2 := by
    rw [mean_head hn θ hX hY hZ hR hs]
    unfold Data.row
    ring
  simp_rw [he,av_sub,av_mul] at hrow
  rw [mean_u_sq hn θ hR] at hrow
  linarith only [hlo,hrow,mean_body θ D hD]

end KuramotoCore.Round12.Hull
end

#print axioms KuramotoCore.Round12.Hull.exclude
