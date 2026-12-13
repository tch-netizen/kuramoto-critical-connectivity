import TangentUpper
import TangentEndpoint

open scoped BigOperators
noncomputable section
namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective
open Round12.WeakStray

variable {n : ℕ}

theorem absolute_quarter_deficit_pos : 0<weakDeficit weakShiftRadius :=
  weakDeficit_pos weakShiftRadius_pos

/-- A single positive fourth-order deficit tolerance suffices all the way down to
    the algebraic endpoint. There is no individual phase cutoff assumption. -/
theorem absolute_quarter_root_sync (hn : 0<n) (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ)
    (hdegree : ∀i,S7Explicit.mu0*(n:ℝ)≤(G.degree i:ℝ)+1)
    (hdef : (n:ℝ)-Real.sqrt (orderNormSq (fun i=>4*θ i))≤weakDeficit weakShiftRadius*(n:ℝ)) :
    Synchronous θ := by
  apply tangent_endpoint hn G h hdegree hdef
  intro ψ α B j m t M hψ _hB hθ hM hnB hshift hdegree' ht hβ htorque hfar hz
  let b := weakShiftRadius/4
  have hb : 0≤b := div_nonneg weakShiftRadius_pos.le (by norm_num)
  have hb1 : b≤1/10^30 := by dsimp [b]; linarith only [weakShiftRadius_tiny]
  have hdeg := av_degree_endpoint hM G B hnB hdegree'
  have hlow := tangent_lower hn G hψ B α j m t hθ M hM hnB hshift hdegree' ht hβ htorque hfar
  have hu := tangent_upper M hM G ψ B α j m t hθ hshift b hb hb1 ht hψ hnB hdeg hz
  have hW := tangent_fourth_bound M hM G B j t hnB hdeg hshift b ht
  have hV := tangent_variance_bound M hM G hψ B α j m t hθ hnB hdeg hshift b hb hb1 ht
  obtain ⟨hVb,hVs⟩ := variance_controls hn B t M hM hnB b hb ht hβ htorque
  have hOL := (loss_components hM G B j t hnB hdeg).1
  exact endpoint_absorption b (shift (masses M B j)) (externalMass M B) (total M B t 2)
    (oppMass M G B j) (loss M G B j t) (total M B t 4) (weakFar weakShiftRadius) (1/800000)
    hb (shift_nonneg (masses M B j)) (external_nonneg hM B) (square_total_nonneg hM B t)
    (oppMass_nonneg hM G B j) (loss_nonneg hM G B j t hnB hdeg)
    (fourth_total_nonneg hM B t) (weakFar_pos weakShiftRadius_pos)
    (weakFar_le_one weakShiftRadius_pos (by linarith only [weakShiftRadius_tiny]))
    rfl hb1 hshift hOL hVb hVs hW hV (hlow.trans hu)

theorem absolute_quarter_root_connectivity (hn : 2≤n) (G : Graph n)
    {θ : Phase n} (h : IsLocalMinimum G θ)
    (hconn : S7Explicit.mu0≤connectivity G)
    (hdef : (n:ℝ)-Real.sqrt (orderNormSq (fun i=>4*θ i))≤weakDeficit weakShiftRadius*(n:ℝ)) :
    Synchronous θ := by
  classical
  exact absolute_quarter_root_sync (by omega) G h
    (Round12.Projective.closed_degree_of_connectivity hn G S7Explicit.mu0
      (by linarith only [S7Explicit.mu0_bounds.2]) hconn) hdef

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.absolute_quarter_root_connectivity
