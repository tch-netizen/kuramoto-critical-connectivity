import CurrentBoxes
import ProjectiveDihedralBasics

noncomputable section
namespace KuramotoCore.Round12.Current
open Real Quartic QuarterSupport

variable {n : ℕ} {G : Graph n} {R x y z : ℝ}

def Feasible (G : Graph n) (R x y z : ℝ) : Prop :=
  ∃(θ : Phase n) (j : Fin n → Fin 4), IsLocalMinimum G θ ∧ ¬Synchronous θ ∧
    av (fun i=>cos (4*θ i))=R ∧ av (fun i=>sin (4*θ i))=0 ∧
    (∀i,Sector (j i) (θ i)) ∧ mass j=boxes x y z

theorem reflect_sector (r k : Fin 4) (u : ℝ) (hu : Sector k u) :
    Sector (r-k) (angle r-u) := by
  obtain ⟨t,m,he,ht⟩ := hu
  have hd : ∃a : ℤ,angle r-angle k=angle (r-k)+2*π*(a:ℝ) := by
    fin_cases r <;> fin_cases k <;>
      first | (refine ⟨0,?_⟩; norm_num [angle,Fin.sub_def,Fin.neg_def] <;> ring1)
            | (refine ⟨-1,?_⟩; norm_num [angle,Fin.sub_def,Fin.neg_def]; ring1)
  obtain ⟨a,ha⟩ := hd
  refine ⟨-t,a-m,?_,by rwa [abs_neg]⟩
  push_cast
  linarith only [he,ha]

theorem Feasible.reflect (h : Feasible G R x y z) (r : Fin 4)
    (x' y' z' : ℝ) (hm : ∀k,boxes x y z (r-k)=boxes x' y' z' k) :
    Feasible G R x' y' z' := by
  obtain ⟨θ,j,hl,hns,hR,h0,hj,hb⟩ := h
  let φ : Phase n := fun i=>angle r-θ i
  have hu (i : Fin n) : 4*φ i= -(4*θ i)+(r.val:ℤ)*(2*π) := by
    unfold φ angle
    push_cast
    ring
  refine ⟨φ,fun i=>r-j i,?_,?_,?_,?_,fun i=>reflect_sector r (j i) (θ i) (hj i),?_⟩
  · simpa only [PhaseSymmetries.rotate,φ,sub_eq_add_neg,add_comm] using
      (PhaseSymmetries.localMinimum_rotate_iff G (fun i=>-θ i) (angle r)).mpr
        (Projective.localMinimum_phase_neg G hl)
  · intro hs
    apply hns
    intro i l
    obtain ⟨a,ha⟩ := hs l i
    unfold φ at ha
    exact ⟨a,by linarith only [ha]⟩
  · simpa only [hu,cos_add_int_mul_two_pi,cos_neg] using hR
  · simp only [hu,sin_add_int_mul_two_pi,sin_neg]
    unfold av at h0 ⊢
    rw [Finset.sum_neg_distrib,neg_div,h0,neg_zero]
  · have he (i k : Fin 4) : label (r-i) k=label i (r-k) := by
      clear hu
      fin_cases r <;> fin_cases i <;> fin_cases k <;> rfl
    funext k
    rw [←hm,←hb]
    exact av_congr (fun i=>he (j i) k)

theorem Feasible.swap (h : Feasible G R x y z) : Feasible G R y x (-z) := by
  apply h.reflect 1
  intro k
  fin_cases k <;> norm_num [boxes,Fin.sub_def,Fin.neg_def] <;> ring

theorem Feasible.abs (h : Feasible G R x y z) : Feasible G R |x| |y| z := by
  have h₁ : Feasible G R |x| y z := by
    rcases le_total 0 x with hx|hx
    · rwa [abs_of_nonneg hx]
    rw [abs_of_nonpos hx]
    apply h.reflect 2
    intro k
    fin_cases k
    · change (1-2*x+z)/4=(1+2*(-x)+z)/4
      ring
    · change (1+2*y-z)/4=(1+2*y-z)/4
      ring
    · change (1+2*x+z)/4=(1-2*(-x)+z)/4
      ring
    · change (1-2*y-z)/4=(1-2*y-z)/4
      ring
  rcases le_total 0 y with hy|hy
  · rwa [abs_of_nonneg hy]
  rw [abs_of_nonpos hy]
  apply h₁.reflect 0
  intro k
  fin_cases k
  · change (1+2*|x|+z)/4=(1+2*|x|+z)/4
    ring
  · change (1-2*y-z)/4=(1+2*(-y)-z)/4
    ring
  · change (1-2*|x|+z)/4=(1-2*|x|+z)/4
    ring
  · change (1+2*y-z)/4=(1-2*(-y)-z)/4
    ring

theorem Feasible.estimate (h : Feasible G R x y z) (hn : 0<n) {μ : ℝ}
    (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1) (hm : 6929/10000≤μ) (hm' : μ≤6930/10000)
    (p : Offer) (hp : p.Valid) {a b L : ℤ} (hc : Covers p a b L)
    (hx : 0≤x) (hx' : x≤(a:ℝ)/10000)
    (hy : 0≤y) (hy' : y≤(a:ℝ)/10000) (hz : |z|≤(b:ℝ)/10000) :
    gap μ x y z≤(L:ℝ)/10000*(1-R) := by
  obtain ⟨θ,j,hl,_,hR,h0,hj,hb⟩ := h
  have he := apply_offer hn G hl hd hR h0 j hj p hp (L:=(L:ℝ)/10000)
    (by rw [hb]; exact fun k u hu=>row_of_corners p k u hu hc hm hm' hx hx' hy hy' hz)
  rw [hb] at he
  exact he

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.Feasible.abs
#print axioms KuramotoCore.Round12.Current.Feasible.estimate
