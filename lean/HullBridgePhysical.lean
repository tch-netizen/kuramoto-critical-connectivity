import HullBridgeInterpolation
import HullPhysical
import ProjectiveDihedralBasics

noncomputable section
namespace KuramotoCore.Round12.Hull.Bridge
open Real Quartic

variable {n : ℕ} {θ : Phase n} {μ X Y Z R : ℝ}

def SafeRow (θ : Phase n) (f : ℝ → ℝ) : Prop :=
  av (fun i=>sin (2*θ i)^2*f (θ i)) ≤ 0

private theorem safe_add {f g : ℝ → ℝ} (hf : SafeRow θ f) (hg : SafeRow θ g) :
    SafeRow θ (fun x=>f x+g x) := by
  unfold SafeRow at *
  simp only [mul_add,av_add]
  exact add_nonpos hf hg

private theorem safe_scale {f : ℝ → ℝ} (hf : SafeRow θ f) {a : ℝ} (ha : 0≤a) :
    SafeRow θ (fun x=>a*f x) := by
  unfold SafeRow at *
  simp only [mul_left_comm _ a,av_mul]
  exact mul_nonpos_of_nonneg_of_nonpos ha hf

private theorem safe_sum {f : Fin 8 → ℝ → ℝ} (hf : ∀ i,SafeRow θ (f i)) :
    SafeRow θ (fun x=>∑i,f i x) := by
  unfold SafeRow av at *
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_div]
  exact Finset.sum_nonpos (fun i _=>hf i)

theorem safe_physical (hn : 0<n) (G : Graph n) (h : IsLocalMinimum G θ)
    (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (hX : av (fun i=>cos (θ i))=X)
    (hY : av (fun i=>sin (θ i))=Y)
    (hZ : av (fun i=>cos (2*θ i))=Z)
    (hR : av (fun i=>cos (4*θ i))=R)
    (hs : av (fun i=>sin (4*θ i))=0)
    (D : Data) (hD : D.Valid) : SafeRow θ (D.row μ X Y Z R) := by
  have hlo := physical_lower G h hd D hD
  rw [mean_kernel hn θ hR hs] at hlo
  have he (i : Fin n) :
      sin (2*θ i)^2*D.row μ X Y Z R (θ i) =
      μ*(sin (2*θ i)^2*D.A (θ i))-av (fun j=>head D (θ i) (θ j))-
        (D.s*(1-R)/2)*sin (2*θ i)^2 := by
    rw [mean_head hn θ hX hY hZ hR hs]
    unfold Data.row
    ring
  unfold SafeRow
  simp_rw [he,av_sub,av_mul]
  rw [mean_u_sq hn θ hR]
  linarith only [hlo,mean_body θ D hD]

/-- The reflected test is the same physical inequality on the phase π/2−θ.
Its multiplier sin²(2θ) is unchanged and the moment tuple is (Y,X,−Z,R). -/
theorem safe_reflected (hn : 0<n) (G : Graph n) (h : IsLocalMinimum G θ)
    (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (hX : av (fun i=>cos (θ i))=X)
    (hY : av (fun i=>sin (θ i))=Y)
    (hZ : av (fun i=>cos (2*θ i))=Z)
    (hR : av (fun i=>cos (4*θ i))=R)
    (hs : av (fun i=>sin (4*θ i))=0)
    (D : Data) (hD : D.Valid) :
    SafeRow θ (fun x=>D.row μ Y X (-Z) R (π/2-x)) := by
  let φ : Phase n := fun i=>π/2-θ i
  have hm : IsLocalMinimum G φ := by
    have hh := (PhaseSymmetries.localMinimum_rotate_iff G (fun i=>-θ i) (π/2)).mpr
      (Projective.localMinimum_phase_neg G h)
    simpa only [PhaseSymmetries.rotate,φ,sub_eq_neg_add] using hh
  have h₂ (i : Fin n) : 2*φ i=π-2*θ i := by unfold φ; ring
  have h₄ (i : Fin n) : 4*φ i=2*π-4*θ i := by unfold φ; ring
  have hx : av (fun i=>cos (φ i))=Y := by simpa only [φ,cos_pi_div_two_sub] using hY
  have hy : av (fun i=>sin (φ i))=X := by simpa only [φ,sin_pi_div_two_sub] using hX
  have hz : av (fun i=>cos (2*φ i))= -Z := by
    simp only [h₂,cos_pi_sub,av,Finset.sum_neg_distrib,neg_div]
    exact congrArg Neg.neg hZ
  have hr : av (fun i=>cos (4*φ i))=R := by simpa only [h₄,cos_two_pi_sub] using hR
  have hs' : av (fun i=>sin (4*φ i))=0 := by
    simp only [h₄,sin_two_pi_sub,av,Finset.sum_neg_distrib,neg_div]
    rw [←show av (fun i=>sin (4*θ i))=(∑i,sin (4*θ i))/(n:ℝ) from rfl,hs,neg_zero]
  have hf := safe_physical hn G hm hd hx hy hz hr hs' D hD
  simp only [SafeRow,h₂,sin_pi_sub] at hf
  exact hf

theorem exclude (hn : 0<n) (G : Graph n) (h : IsLocalMinimum G θ)
    {p : Plan} (hpw : ∀ r i j,0≤p.weight r i j)
    (hd : p.μ*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (hX : av (fun i=>cos (θ i))=X)
    (hY : av (fun i=>sin (θ i))=Y)
    (hZ : av (fun i=>cos (2*θ i))=Z)
    (hR : av (fun i=>cos (4*θ i))=R)
    (hs : av (fun i=>sin (4*θ i))=0) (hr' : R<1)
    {A B : Data} (hA : A.Valid) (hB : B.Valid) (hh : Rows p A B)
    {w : Fin 8 → ℝ} {t : ℝ} (ht : 0<t) (ht' : t≤1) (hr : R=1-t/10)
    (hw : Coords p t w X Y Z) : False := by
  have hu := safe_physical hn G h hd hX hY hZ hR hs
  have hv := safe_reflected hn G h hd hX hY hZ hR hs
  have hp (r : Bool) (i : Fin 8) (k : Fin 4) : 0≤(p.weight r i k:ℝ) := by
    exact_mod_cast hpw r i k
  have hi (r : Bool) (i : Fin 8) : SafeRow θ (blend p A B r i X Y Z R) :=
    safe_add (safe_add (safe_add (safe_scale (hu A hA) (hp r i 0))
      (safe_scale (hv A hA) (hp r i 1))) (safe_scale (hu B hB) (hp r i 2)))
      (safe_scale (hv B hB) (hp r i 3))
  have hj (i : Fin 8) : SafeRow θ (mix p A B t i X Y Z R) :=
    safe_add (safe_scale (hi false i) (sub_nonneg.mpr ht')) (safe_scale (hi true i) ht.le)
  have hsum := safe_sum (fun i=>safe_scale (hj i) (hw.pos i))
  exact (not_lt_of_ge hsum) (mean_strict hn θ hR hr' _ (hh.positive hw ht ht' hr))

#print axioms SafeRow
#print axioms safe_physical
#print axioms safe_reflected
#print axioms exclude

end KuramotoCore.Round12.Hull.Bridge
end
