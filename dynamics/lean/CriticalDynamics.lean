import DegreeBridge
import GraphDichotomy

/-!
A conditional endpoint theorem. The three inputs are independent obligations:
standard gradient-flow analysis, exclusion of non-square PSD equilibria
from the static certificates, and the grounded lower witnesses.
No value for the critical density is assumed in the analytic input.
-/
open Set
namespace Dynamics.Quarter

def UniversalDynamics (τ : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ G : Graph n, τ ≤ density G → GlobalSync G

noncomputable def dynamicalThreshold : ℝ := sInf {τ | UniversalDynamics τ}

def FlowTheory : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ G : Graph n, AnalyticInputs G

def FlatTransfer (m : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ G : Graph n, m*(n:ℝ) ≤ (delta G:ℝ)+1 → FlatOnlyFourth G

def LowerFamily (m : ℝ) : Prop :=
  ∀ τ : ℝ, τ < m → ∃ n : ℕ, 2 ≤ n ∧ ∃ G : Graph n, τ ≤ density G ∧ StrictWitness G

theorem threshold_iff {m : ℝ} (hm : 1/2 < m) (hm' : m ≤ 1)
    (ha : FlowTheory) (hflat : FlatTransfer m) (hw : LowerFamily m)
    (τ : ℝ) : UniversalDynamics τ ↔ m ≤ τ := by
  constructor
  · intro hu
    by_contra! h
    obtain ⟨n,hn,G,hg,hs⟩ := hw τ h
    obtain ⟨f,hf,_⟩ := ha n hn G
    exact not_sync_of_witness (by omega) ⟨f,hf⟩ hs (hu n hn G hg)
  · intro ht n hn G hd
    obtain ⟨hc,hb⟩ := density_bridge hn hm hm' (ht.trans hd)
    exact sync_of_flat_only_fourth (by omega) (ha n hn G) hc (hflat n hn G hb)

theorem exact_endpoint {m : ℝ} (hm : 1/2 < m) (hm' : m ≤ 1)
    (ha : FlowTheory) (hflat : FlatTransfer m) (hw : LowerFamily m) :
    dynamicalThreshold = m ∧ UniversalDynamics m := by
  have ht := threshold_iff hm hm' ha hflat hw
  have he : {τ | UniversalDynamics τ} = Ici m := Set.ext (fun τ => ht τ)
  exact ⟨by rw [dynamicalThreshold,he,csInf_Ici], (ht m).mpr le_rfl⟩

#print axioms threshold_iff
#print axioms exact_endpoint
end Dynamics.Quarter
