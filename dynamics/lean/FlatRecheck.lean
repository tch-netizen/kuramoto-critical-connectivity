import FlatTransport
import FlatInputs

/-!
Only the first field of Current.Residual is loosened from a fixed lower
cutoff to positivity. No theorem about a local minimum is used as a
theorem about a stationary point without kernel rechecking.
-/

noncomputable def Dynamics.Flat.zeroDeficit (_ : ℝ) : ℝ := 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM Dynamics.Transport.perform

open Dynamics.Flat.Round12
#print axioms Quartic.closed_fourth_lower90
#print axioms orderNormSq_cap6929
#print axioms Current.region_of_minimum
#print axioms Current.Region.orient
#print axioms Current.Region.refined
#print axioms SectorTrial.Represents.excludes
#print axioms SmallArc.small_weights
#print axioms SmallArc.all_excluded
