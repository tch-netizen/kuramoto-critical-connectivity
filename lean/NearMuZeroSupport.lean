import NearQuarterNonsynchronousRepair

open scoped BigOperators

namespace KuramotoCore.Round12.TinyTrial

theorem localMinimum_single_retained_quarter_synchronous_069 {n : ℕ} (hn : 0<n)
    (G : Graph n) [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ)
    (α : ℝ) (B : Finset (Fin n)) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (μ ε : ℝ) (hμ : 69/100≤μ) (hε : 0≤ε) (hsmall : ε≤1/48000)
    (hu : ∀ a,|u a|≤ε)
    (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1)
    (hbad : ((outside B).card : ℝ)≤3*ε*(n : ℝ))
    (l : Fin 4) (hl : ∀ a∈B,j a=l) : Synchronous θ := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hpre := dense_degree_preconnected hn G μ (by linarith only [hμ]) hdegree
  let q : ℝ := (31/100)*(n : ℝ)
  have hq : 0≤q := by dsimp [q]; positivity
  have hmiss : ∀ a,missingCount G a≤q := by
    intro a
    have hd := degree_add_missingCount G a
    have hm := mul_le_mul_of_nonneg_right hμ hnR.le
    dsimp [q]
    nlinarith only [hd,hdegree a,hm]
  have hproj := single_quarter_projection_lower θ α B j m u hθ ε hε hu hbad l hl
  have hnorm := rotated_projection_sq_le_order θ (α+QuarterSupport.angle l)
  have heps := mul_le_mul_of_nonneg_right hsmall hnR.le
  have hprojlo : (9/10)*(n : ℝ)≤∑ a,Real.cos (θ a-(α+QuarterSupport.angle l)) := by
    nlinarith only [hproj,heps]
  have hprojpos : 0≤∑ a,Real.cos (θ a-(α+QuarterSupport.angle l)) :=
    (by positivity : (0 : ℝ)≤(9/10)*(n : ℝ)).trans hprojlo
  have hsq := mul_self_le_mul_self (show (0 : ℝ)≤(9/10)*(n : ℝ) by positivity) hprojlo
  have hr : q^2<orderNormSq θ := by
    dsimp [q]
    nlinarith only [hnorm,hsq,sq_pos_of_pos hnR]
  have hp := positive_projection_of_disk_bound G h q hq hmiss hr
  exact synchronous_of_positive_projection G hpre θ (cosOrder θ) (sinOrder θ)
    hp (fun a => (localMinimum_vertex_conditions G h a).1)

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.localMinimum_single_retained_quarter_synchronous_069

