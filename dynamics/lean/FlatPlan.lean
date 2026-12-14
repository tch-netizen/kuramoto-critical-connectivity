import FlatTransport
import Round12Exact

set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM Dynamics.Transport.showPlan
