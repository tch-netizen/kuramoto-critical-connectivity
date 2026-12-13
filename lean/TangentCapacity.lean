import TangentGeometry
import WeakTangentLimits
import WeakShiftVertex

open scoped BigOperators
noncomputable section
namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

theorem mass_range {m : Fin 4→ℝ} (hs : shift m≤1/10^30) (p : Fin 4) :
    1/2≤m p ∧ m p≤2 := by
  have h := abs_le.mp ((delta_bound m p).trans hs)
  unfold delta mStar at h
  have hd : 82528458/100000000≤criticalD ∧ criticalD≤82528459/100000000 := d_box
  split at h <;> constructor <;> linarith

theorem exact_density : S7Explicit.mu0=(1+2*d)/(3+d) := by
  have hp := S7Explicit.canonicalQ_spec.1
  unfold S7Explicit.mu0 S7Algebra.candidateValue d criticalD
  field_simp
  ring

theorem av_degree_endpoint {M : ℝ} (hM : 0<M) (G : Graph n) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (hn : (B.card:ℝ)=(3+d)*M)
    (hdegree : ∀ a,S7Explicit.mu0*(n:ℝ)≤(G.degree a:ℝ)+1)
    (i : Fin n) :
    (1+2*d)-externalMass M B≤av M B (fun v=>closedEdge G i v) := by
  have he : (1+2*d)*M=S7Explicit.mu0*(B.card:ℝ) := by
    rw [hn,exact_density,← mul_assoc,div_mul_cancel₀ _ (by linarith only [d_pos] : 3+d≠0)]
  have hcard : (B.card:ℝ)≤n := by exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
  have hden := (mul_le_mul_of_nonneg_left hcard
    (by linarith only [S7Explicit.mu0_bounds.1] : 0≤S7Explicit.mu0)).trans (hdegree i)
  have ha := sum_main_add_outside B (fun v=>closedEdge G i v)
  rw [closedEdge_sum] at ha
  rw [av,le_div_iff₀ hM,externalMass,sub_mul,div_mul_cancel₀ _ hM.ne']
  have hb : (∑v∈outside B,closedEdge G i v)≤((outside B).card:ℝ) := closedEdge_capacity G _ i
  linarith only [he,hden,ha,hb]

theorem contact_cap {M : ℝ} (hM : 0<M) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (p q : Fin 4) :
    contact M G B j p q≤masses M B j p*masses M B j q := by
  unfold contact
  refine le_trans (av_mono hM (g:=fun _=>masses M B j q)
    (fun i _=>av_le_mass hM G B j q i)) ?_
  rw [av_const]
  exact le_rfl

theorem contact_degree {M : ℝ} (hM : 0<M) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (hdeg : ∀i,(1+2*d)-externalMass M B≤av M B (fun v=>closedEdge G i v))
    (p : Fin 4) :
    masses M B j p*(1+2*d-externalMass M B)≤
      masses M B j p*masses M B j p+contact M G B j p (p+1)+
      2*oppMass M G B j+contact M G B j (p+3) p := by
  have hh : av M (group B j p) (fun _=>1+2*d-externalMass M B)≤
      av M (group B j p) (fun i=>masses M B j p+
        av M (group B j (p+1)) (fun v=>closedEdge G i v)+
        oppRow M G B j i+av M (group B j (p+3)) (fun v=>closedEdge G i v)) := by
    apply av_mono hM
    intro i hi
    have hji := (Finset.mem_filter.mp hi).2
    have ht := hdeg i
    rw [av_four M B j _ p] at ht
    rw [oppRow,hji]
    exact ht.trans (add_le_add (add_le_add (add_le_add (av_le_mass hM G B j p i)
      le_rfl) le_rfl) le_rfl)
  rw [av_const,av_add,av_add,av_add,av_const] at hh
  rw [contact_symm M G B j (p+3) p]
  exact hh.trans (add_le_add (add_le_add le_rfl (oppRow_group hM G B j p)) le_rfl)

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.contact_degree
