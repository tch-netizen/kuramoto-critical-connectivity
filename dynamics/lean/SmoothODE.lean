import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith

/-! Two-sided global solutions for bounded Lipschitz autonomous fields.
The bound gives a Picard box on any prescribed time interval. Uniqueness
on overlaps justifies defining the global path pointwise. -/
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {K : ℝ≥0}

theorem exists_global_solution [CompleteSpace E] (hL : LipschitzWith K F)
    {C : ℝ} (hb : ∀ x, ‖F x‖ ≤ C) (x : E) :
    ∃ X : ℝ → E, X 0 = x ∧ ∀ t : ℝ, HasDerivAt X (F (X t)) t := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb x)
  have hb' (T : ℝ) : ∃ X : ℝ → E, X 0 = x ∧
      ∀ t, |t| < |T| + 1 → HasDerivAt X (F (X t)) t := by
    let b := |T| + 1
    have hbr : 0 < b := by unfold b; positivity
    have hp : IsPicardLindelof (fun _ => F) (-b) 0 b x K (C*b) C := by
      refine ⟨⟨neg_nonpos.mpr hbr.le,hbr.le⟩,mul_nonneg hC hbr.le,
        fun _ _ => hL.lipschitzOnWith, fun _ _ => continuousOn_const,
        fun _ _ y _ => hb y, ?_⟩
      simp
    obtain ⟨X,h₀,hX⟩ := IsPicardLindelof.exists_forall_hasDerivWithinAt_Icc_eq x hp
    refine ⟨X,h₀,?_⟩
    intro t ht
    obtain ⟨hl,hr⟩ := abs_lt.mp ht
    exact (hX t ⟨hl.le,hr.le⟩).hasDerivAt (Icc_mem_nhds hl hr)
  choose X h₀ hX using hb'
  have agree (t s : ℝ) (ht : |t| < |s| + 1) : X t t = X s t := by
    let b := min (|t| + 1) (|s| + 1)
    have ht' : |t| < b := lt_min (lt_add_one _) ht
    have hbr : 0 < b := (abs_nonneg _).trans_lt ht'
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => Set.univ)
      (a := -b) (b := b) (t₀ := (0:ℝ)) (f := X t) (g := X s)
      (fun _ _ => hL.lipschitzOnWith) ⟨neg_lt_zero.mpr hbr,hbr⟩ ?_ ?_
      ((h₀ t).trans (h₀ s).symm) (abs_lt.mp ht')
    · exact fun u hu => ⟨hX t _ ((abs_lt.mpr hu).trans_le (min_le_left _ _)),trivial⟩
    · exact fun u hu => ⟨hX s _ ((abs_lt.mpr hu).trans_le (min_le_right _ _)),trivial⟩
  refine ⟨fun t => X t t,h₀ 0,?_⟩
  intro t
  have he : (fun s => X s s) =ᶠ[𝓝 t] X t := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (lt_add_one |t|))]
      with s hs
    exact agree s t hs
  exact (hX t t (lt_add_one _)).congr_of_eventuallyEq he

theorem global_time_law (hL : LipschitzWith K F) (φ : ℝ → E → E)
    (init : ∀ x, φ 0 x = x)
    (ode : ∀ x t, HasDerivAt (fun s => φ s x) (F (φ t x)) t)
    (s t : ℝ) (x : E) : φ s (φ t x) = φ (s+t) x := by
  have h (u : ℝ) : HasDerivAt (fun v => φ (v+t) x) (F (φ (u+t) x)) u := by
    have ha := (hasDerivAt_id' u).add_const t
    simpa only [Function.comp_def, one_mul, mul_one, one_smul, smul_eq_mul] using
      (ode x (u+t)).scomp u ha
  have he := ODE_solution_unique_univ (v := fun _ => F) (s := fun _ => Set.univ)
    (t₀ := 0) (f := fun u => φ u (φ t x)) (g := fun u => φ (u+t) x)
    (fun _ => hL.lipschitzOnWith) (fun u => ⟨ode _ _,trivial⟩) (fun u => ⟨h u,trivial⟩)
    (by simp [init])
  exact congrFun he s

theorem negative_time_lipschitz (hL : LipschitzWith K F) (φ : ℝ → E → E)
    (init : ∀ x, φ 0 x = x)
    (ode : ∀ x t, HasDerivAt (fun s => φ s x) (F (φ t x)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    LipschitzWith ⟨Real.exp (K*t),(Real.exp_pos _).le⟩ (φ (-t)) := by
  let X (x : E) (s : ℝ) := φ (-s) x
  have hd (x : E) (u : ℝ) : HasDerivAt (X x) (-F (X x u)) u := by
    simpa only [X, Function.comp_def, neg_smul, one_smul] using
      (ode x (-u)).scomp u (hasDerivAt_id' u).neg
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hl : LipschitzWith K (fun z => -F z) := hL.neg
  have h := dist_le_of_trajectories_ODE (v := fun _ z => -F z)
    (f := X x) (g := X y) (a := 0) (b := t) (δ := dist x y)
    (fun _ => hl) (fun u _ => (hd _ u).continuousAt.continuousWithinAt)
    (fun u _ => (hd _ u).hasDerivWithinAt)
    (fun u _ => (hd _ u).continuousAt.continuousWithinAt)
    (fun u _ => (hd _ u).hasDerivWithinAt)
    (by simp [X,init]) t ⟨ht,le_rfl⟩
  rw [sub_zero,mul_comm (dist x y)] at h
  exact h

#print axioms exists_global_solution
#print axioms global_time_law
#print axioms negative_time_lipschitz
end Dynamics
