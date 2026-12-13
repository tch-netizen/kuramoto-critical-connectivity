import RaysChecklist
import RayCell16Data

namespace KuramotoCore.Round12.Rays.Cell16

set_option maxRecDepth 35000
set_option maxHeartbeats 30000000
set_option Elab.async false

private theorem p0h000 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p0 false (0,false) (0,false)) := by
  decide +kernel

private theorem p0h001 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p0 true (0,false) (0,false)) := by
  decide +kernel

private theorem p0h010 :
    RaySign.check .leaf (form p0 false (0,false) (0,true)) := by
  decide +kernel

private theorem p0h011 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) (.node false .leaf .leaf)) (.node false (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf)) .leaf) (.node true (.node true (.node false .leaf (.node true (.node true (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node true .leaf (.node true .leaf .leaf)))))) .leaf) .leaf)) .leaf) .leaf)) (form p0 true (0,false) (0,true)) := by
  decide +kernel

private theorem p0h020 :
    RaySign.check .leaf (form p0 false (0,false) (1,false)) := by
  decide +kernel

private theorem p0h021 :
    RaySign.check (.node true (.node false (.node true (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false (.node false (.node false .leaf .leaf) .leaf) (.node true (.node false .leaf .leaf) .leaf))) .leaf) .leaf) .leaf) (.node false .leaf .leaf)) (form p0 true (0,false) (1,false)) := by
  decide +kernel

private theorem p0h030 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) (.node true (.node false .leaf .leaf) .leaf)))) .leaf) (.node true (.node true .leaf (.node false (.node true .leaf (.node true .leaf (.node false (.node false .leaf .leaf) .leaf))) .leaf)) (.node true (.node false (.node true (.node true (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true .leaf .leaf) .leaf)) (.node false .leaf (.node false .leaf .leaf))) .leaf) (.node true .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)))) (.node false .leaf (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf))))) (.node false (.node true .leaf (.node false (.node true .leaf (.node true .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)))) .leaf)) .leaf)) (.node false .leaf (.node false (.node true (.node true (.node false (.node true .leaf .leaf) (.node true (.node true .leaf (.node false .leaf .leaf)) (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)))) .leaf) .leaf) (.node true (.node true .leaf (.node false (.node true (.node true .leaf .leaf) .leaf) .leaf)) .leaf)))) (.node true .leaf (.node true .leaf .leaf))) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p0 false (0,false) (1,true)) := by
  decide +kernel

private theorem p0h031 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false .leaf .leaf)) (.node false (.node false .leaf .leaf) .leaf)) .leaf) (.node false (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf) .leaf) (form p0 true (0,false) (1,true)) := by
  decide +kernel

private theorem p0h040 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node true (.node true .leaf (.node false .leaf (.node false .leaf (.node false .leaf .leaf)))) .leaf) .leaf) .leaf) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) .leaf) (.node true (.node false .leaf (.node false .leaf (.node true (.node false .leaf (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) .leaf))) .leaf)) (form p0 false (0,false) (2,false)) := by
  decide +kernel

private theorem p0h041 :
    RaySign.check .leaf (form p0 true (0,false) (2,false)) := by
  decide +kernel

private theorem p0h050 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) (form p0 false (0,false) (2,true)) := by
  decide +kernel

private theorem p0h051 :
    RaySign.check (.node true .leaf .leaf) (form p0 true (0,false) (2,true)) := by
  decide +kernel

private theorem p0h060 :
    RaySign.check .leaf (form p0 false (0,false) (3,false)) := by
  decide +kernel

private theorem p0h061 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false .leaf .leaf)) (.node true .leaf .leaf)) .leaf) (.node false .leaf .leaf)) (.node true (.node false (.node false .leaf (.node true .leaf .leaf)) .leaf) (.node false .leaf .leaf))) .leaf) .leaf) (.node true (.node false .leaf (.node false .leaf (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf))) .leaf)) (form p0 true (0,false) (3,false)) := by
  decide +kernel

private theorem p0h070 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) (.node true (.node true .leaf (.node false (.node true (.node true .leaf (.node false .leaf .leaf)) (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf)) (.node true .leaf (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf))))) (.node true (.node false .leaf (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf)) .leaf))) (.node false (.node true .leaf (.node true (.node false (.node true .leaf .leaf) .leaf) (.node false .leaf .leaf))) (.node true .leaf (.node true .leaf .leaf)))) (.node false .leaf (.node false .leaf (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf)))) (.node true .leaf (.node false (.node false (.node true (.node true .leaf (.node false (.node true .leaf .leaf) (.node true .leaf .leaf))) (.node true (.node false .leaf (.node false .leaf .leaf)) .leaf)) (.node true .leaf (.node true .leaf .leaf))) .leaf))) .leaf) (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf)) .leaf) (.node true .leaf (.node true .leaf (.node false (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf) .leaf)))) .leaf) (.node true (.node true (.node false .leaf (.node true (.node true .leaf (.node true (.node true .leaf .leaf) .leaf)) .leaf)) .leaf) .leaf)) (form p0 false (0,false) (3,true)) := by
  decide +kernel

private theorem p0h071 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p0 true (0,false) (3,true)) := by
  decide +kernel

private theorem p0h110 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p0 false (0,true) (0,true)) := by
  decide +kernel

private theorem p0h111 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p0 true (0,true) (0,true)) := by
  decide +kernel

private theorem p0h120 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node true .leaf .leaf) (.node true .leaf (.node true .leaf .leaf))) .leaf) .leaf) (.node true (.node true .leaf (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true .leaf .leaf) .leaf))) (.node true (.node false .leaf (.node false .leaf .leaf)) .leaf)) (.node true .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf))))) (.node true (.node false .leaf .leaf) .leaf))) (.node false (.node true .leaf (.node true (.node false .leaf .leaf) .leaf)) (.node true .leaf .leaf))) (.node false .leaf (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)))) (.node true .leaf (.node false (.node false (.node true (.node true .leaf (.node false (.node true .leaf .leaf) (.node true .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf))))) (.node true (.node false .leaf .leaf) .leaf)) (.node true .leaf (.node true .leaf .leaf))) .leaf))) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) (.node true (.node true (.node true (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node true .leaf (.node true .leaf .leaf))))))) .leaf) .leaf) .leaf)) (.node false (.node true .leaf (.node false (.node true .leaf (.node false (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf)) .leaf)) (form p0 false (0,true) (1,false)) := by
  decide +kernel

private theorem p0h121 :
    RaySign.check (.node true (.node true (.node true (.node false (.node true (.node false (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p0 true (0,true) (1,false)) := by
  decide +kernel

private theorem p0h130 :
    RaySign.check .leaf (form p0 false (0,true) (1,true)) := by
  decide +kernel

private theorem p0h131 :
    RaySign.check (.node true (.node false (.node true (.node true (.node true (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) (.node true .leaf .leaf)) .leaf) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node true (.node false .leaf .leaf) .leaf)) (.node false (.node true (.node false .leaf .leaf) (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf)) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (.node false .leaf .leaf)) (form p0 true (0,true) (1,true)) := by
  decide +kernel

private theorem p0h140 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node true (.node false (.node true (.node false .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p0 false (0,true) (2,false)) := by
  decide +kernel

private theorem p0h141 :
    RaySign.check (.node true (.node true (.node false .leaf (.node false .leaf (.node true .leaf (.node true .leaf .leaf)))) .leaf) (.node true .leaf (.node false (.node false (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf .leaf)))))) .leaf) .leaf))) (form p0 true (0,true) (2,false)) := by
  decide +kernel

private theorem p0h150 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) (.node true (.node false .leaf .leaf) .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false .leaf .leaf))) (.node true (.node true .leaf .leaf) .leaf)) (.node false (.node false (.node true (.node false .leaf .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf)) (.node true (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (form p0 false (0,true) (2,true)) := by
  decide +kernel

private theorem p0h151 :
    RaySign.check .leaf (form p0 true (0,true) (2,true)) := by
  decide +kernel

private theorem p0h160 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node false (.node true .leaf .leaf) (.node true .leaf (.node false .leaf .leaf))) (.node false .leaf (.node true (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf))) (.node true .leaf (.node false (.node true (.node false (.node true .leaf (.node false (.node true (.node false .leaf .leaf) .leaf) (.node true .leaf (.node false .leaf .leaf)))) .leaf) (.node false .leaf (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf))) (.node true .leaf (.node true .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf))))))) .leaf) (.node false (.node false .leaf (.node true (.node true (.node false .leaf (.node false .leaf .leaf)) .leaf) .leaf)) (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false (.node false .leaf .leaf) (.node true .leaf (.node true .leaf .leaf)))) (.node false .leaf (.node true (.node true .leaf .leaf) .leaf))) (.node true .leaf (.node true (.node false (.node true .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf))) .leaf) (.node false .leaf (.node false .leaf .leaf))))))) (.node true .leaf (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf))) .leaf) (.node true (.node false (.node false .leaf (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p0 false (0,true) (3,false)) := by
  decide +kernel

private theorem p0h161 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true .leaf .leaf) .leaf)) (.node false .leaf .leaf)) .leaf) (.node true (.node true .leaf .leaf) .leaf)) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node true (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) (form p0 true (0,true) (3,false)) := by
  decide +kernel

private theorem p0h170 :
    RaySign.check .leaf (form p0 false (0,true) (3,true)) := by
  decide +kernel

private theorem p0h171 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node true (.node true (.node false (.node false .leaf (.node false (.node true .leaf .leaf) (.node true .leaf .leaf))) (.node true .leaf .leaf)) .leaf) .leaf) (.node false .leaf (.node true .leaf (.node false .leaf (.node false .leaf .leaf))))) .leaf) (.node false .leaf .leaf)) (.node true (.node true (.node true (.node true (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf)) (.node true .leaf .leaf)) (form p0 true (0,true) (3,true)) := by
  decide +kernel

private theorem p0h220 :
    RaySign.check (.node false .leaf .leaf) (form p0 false (1,false) (1,false)) := by
  decide +kernel

private theorem p0h221 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) (form p0 true (1,false) (1,false)) := by
  decide +kernel

private theorem p0h230 :
    RaySign.check .leaf (form p0 false (1,false) (1,true)) := by
  decide +kernel

private theorem p0h231 :
    RaySign.check (.node true (.node true (.node false (.node true (.node true (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) (.node true .leaf .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (.node false (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.node true (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf))) (.node true (.node true .leaf (.node true (.node true .leaf .leaf) .leaf)) .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node false (.node false (.node false (.node true .leaf (.node false .leaf (.node false (.node false .leaf .leaf) .leaf))) .leaf) .leaf) .leaf)) (form p0 true (1,false) (1,true)) := by
  decide +kernel

private theorem p0h240 :
    RaySign.check .leaf (form p0 false (1,false) (2,false)) := by
  decide +kernel

private theorem p0h241 :
    RaySign.check (.node true (.node false (.node false (.node false (.node true (.node true (.node true (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf) (.node false .leaf (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf))) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) .leaf) (.node true (.node false (.node true (.node false .leaf (.node true .leaf (.node true .leaf (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf)))) .leaf) .leaf) .leaf)) (.node false .leaf .leaf)) (form p0 true (1,false) (2,false)) := by
  decide +kernel

private theorem p0h250 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node true (.node false (.node true (.node false (.node true (.node false (.node true .leaf .leaf) (.node true .leaf (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf))) (.node false .leaf (.node true (.node false (.node true (.node false .leaf (.node true (.node false .leaf (.node true .leaf (.node false .leaf .leaf))) (.node false .leaf .leaf))) .leaf) (.node true (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) (.node false .leaf .leaf))) .leaf))) (.node true .leaf (.node true .leaf (.node false .leaf .leaf)))) (.node false .leaf (.node false .leaf .leaf))) .leaf) (.node false .leaf (.node true (.node false .leaf (.node false .leaf .leaf)) (.node false .leaf (.node false .leaf (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf)))))) (.node true .leaf (.node true .leaf (.node false .leaf .leaf)))) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (form p0 false (1,false) (2,true)) := by
  decide +kernel

private theorem p0h251 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node true (.node true (.node false (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p0 true (1,false) (2,true)) := by
  decide +kernel

private theorem p0h260 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node false (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf) .leaf)) .leaf) .leaf) .leaf) (.node true (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (form p0 false (1,false) (3,false)) := by
  decide +kernel

private theorem p0h261 :
    RaySign.check .leaf (form p0 true (1,false) (3,false)) := by
  decide +kernel

private theorem p0h270 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node true (.node false (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p0 false (1,false) (3,true)) := by
  decide +kernel

private theorem p0h271 :
    RaySign.check .leaf (form p0 true (1,false) (3,true)) := by
  decide +kernel

private theorem p0h330 :
    RaySign.check (.node false .leaf .leaf) (form p0 false (1,true) (1,true)) := by
  decide +kernel

private theorem p0h331 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true .leaf (.node false .leaf (.node true .leaf (.node false .leaf .leaf)))) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) (form p0 true (1,true) (1,true)) := by
  decide +kernel

private theorem p0h340 :
    RaySign.check (.node true (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node false (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf (.node true (.node true (.node false .leaf .leaf) (.node false .leaf (.node false .leaf .leaf))) .leaf))) .leaf) (.node true (.node true .leaf (.node false (.node true (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) (.node true .leaf .leaf)) .leaf) (.node false .leaf .leaf))) .leaf)) (.node true (.node false .leaf .leaf) .leaf))) (.node false (.node true .leaf (.node true .leaf .leaf)) .leaf)) .leaf) .leaf) .leaf) (.node false (.node false (.node false .leaf (.node true .leaf (.node false .leaf (.node true (.node false .leaf .leaf) (.node true (.node false .leaf .leaf) .leaf))))) (.node true .leaf (.node true .leaf (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf)))) .leaf)) .leaf) (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) (.node true .leaf (.node false (.node true .leaf (.node true .leaf (.node false (.node true .leaf (.node false (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf))) .leaf))) (form p0 false (1,true) (2,false)) := by
  decide +kernel

private theorem p0h341 :
    RaySign.check (.node true (.node false (.node false (.node false (.node true .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (form p0 true (1,true) (2,false)) := by
  decide +kernel

private theorem p0h350 :
    RaySign.check .leaf (form p0 false (1,true) (2,true)) := by
  decide +kernel

private theorem p0h351 :
    RaySign.check (.node true (.node false (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) (.node true .leaf .leaf)) (.node true .leaf .leaf)) .leaf) (.node true (.node false .leaf (.node true .leaf (.node true (.node true .leaf .leaf) .leaf))) .leaf)) .leaf) (form p0 true (1,true) (2,true)) := by
  decide +kernel

private theorem p0h360 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) (.node false (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf)) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) (form p0 false (1,true) (3,false)) := by
  decide +kernel

private theorem p0h361 :
    RaySign.check (.node true .leaf (.node true .leaf (.node false (.node true .leaf (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf))) .leaf))) (form p0 true (1,true) (3,false)) := by
  decide +kernel

private theorem p0h370 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) (.node true (.node true .leaf .leaf) .leaf)) (.node false .leaf .leaf)) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) .leaf) (.node true (.node true (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) (.node true .leaf .leaf)) (form p0 false (1,true) (3,true)) := by
  decide +kernel

private theorem p0h371 :
    RaySign.check .leaf (form p0 true (1,true) (3,true)) := by
  decide +kernel

private theorem p0h440 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p0 false (2,false) (2,false)) := by
  decide +kernel

private theorem p0h441 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (form p0 true (2,false) (2,false)) := by
  decide +kernel

private theorem p0h450 :
    RaySign.check .leaf (form p0 false (2,false) (2,true)) := by
  decide +kernel

private theorem p0h451 :
    RaySign.check (.node false (.node true (.node true (.node true (.node true (.node false (.node false .leaf (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf)) .leaf) (.node false (.node false (.node false (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) (.node true (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) (.node false (.node false (.node true (.node false (.node false .leaf (.node true .leaf (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true .leaf .leaf) .leaf)))) .leaf) .leaf) .leaf) .leaf)) (.node true (.node true (.node true (.node true .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node true (.node true .leaf .leaf) .leaf))))))) .leaf) .leaf) .leaf)) (form p0 true (2,false) (2,true)) := by
  decide +kernel

private theorem p0h460 :
    RaySign.check (.node true .leaf .leaf) (form p0 false (2,false) (3,false)) := by
  decide +kernel

private theorem p0h461 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node true (.node true .leaf (.node false .leaf .leaf)) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node true .leaf .leaf)) .leaf) (.node false (.node false (.node true .leaf (.node false (.node true .leaf (.node true (.node false .leaf .leaf) .leaf)) (.node true .leaf .leaf))) .leaf) .leaf)) .leaf) (form p0 true (2,false) (3,false)) := by
  decide +kernel

private theorem p0h470 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node true .leaf (.node false .leaf (.node false (.node true (.node false .leaf (.node true (.node false .leaf (.node true .leaf .leaf)) (.node false .leaf .leaf))) .leaf) (.node true (.node true .leaf .leaf) .leaf)))) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p0 false (2,false) (3,true)) := by
  decide +kernel

private theorem p0h471 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node true (.node false .leaf (.node false .leaf .leaf)) (.node false .leaf (.node false .leaf .leaf))) .leaf) .leaf) .leaf) .leaf) .leaf) (form p0 true (2,false) (3,true)) := by
  decide +kernel

private theorem p0h550 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p0 false (2,true) (2,true)) := by
  decide +kernel

private theorem p0h551 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true .leaf (.node false .leaf .leaf)) (.node false .leaf .leaf)) (.node true (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p0 true (2,true) (2,true)) := by
  decide +kernel

private theorem p0h560 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node false .leaf (.node true .leaf (.node false (.node false (.node true (.node true .leaf (.node true .leaf .leaf)) .leaf) (.node true (.node true .leaf (.node false (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf)) .leaf)) .leaf))) .leaf) (.node false .leaf .leaf)) .leaf) (.node false (.node true .leaf (.node false .leaf (.node false (.node true (.node false (.node false .leaf (.node true .leaf .leaf)) .leaf) (.node false .leaf .leaf)) .leaf))) .leaf)) .leaf) (.node true (.node true (.node false (.node true (.node false .leaf (.node true .leaf (.node true .leaf (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf))))) .leaf) .leaf) .leaf) .leaf)) (form p0 false (2,true) (3,false)) := by
  decide +kernel

private theorem p0h561 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node false (.node false (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) (.node true (.node true .leaf .leaf) .leaf)) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) (form p0 true (2,true) (3,false)) := by
  decide +kernel

private theorem p0h570 :
    RaySign.check .leaf (form p0 false (2,true) (3,true)) := by
  decide +kernel

private theorem p0h571 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node true .leaf .leaf) (.node false .leaf (.node false .leaf .leaf))) (.node true (.node true .leaf .leaf) .leaf)) (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf)) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) (form p0 true (2,true) (3,true)) := by
  decide +kernel

private theorem p0h660 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p0 false (3,false) (3,false)) := by
  decide +kernel

private theorem p0h661 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true .leaf (.node false .leaf (.node false (.node false .leaf .leaf) .leaf))) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf)) (.node true (.node true (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.node false (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) (.node false .leaf .leaf)) (form p0 true (3,false) (3,false)) := by
  decide +kernel

private theorem p0h670 :
    RaySign.check .leaf (form p0 false (3,false) (3,true)) := by
  decide +kernel

private theorem p0h671 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node true (.node true (.node false (.node false (.node false .leaf (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf)) (.node false .leaf (.node true .leaf (.node true .leaf .leaf)))) (.node true .leaf (.node false (.node true .leaf .leaf) .leaf))) .leaf) .leaf) (.node false (.node false .leaf (.node true (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf)) .leaf)) .leaf) .leaf) (.node false .leaf (.node true (.node true (.node true (.node true .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf))) (.node false (.node true .leaf (.node false (.node true .leaf (.node false (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf) .leaf)) .leaf)) .leaf)) (form p0 true (3,false) (3,true)) := by
  decide +kernel

private theorem p0h770 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p0 false (3,true) (3,true)) := by
  decide +kernel

private theorem p0h771 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (form p0 true (3,true) (3,true)) := by
  decide +kernel

theorem p0checked : Checked p0 :=
  checked_of_pass
    ⟨⟨_,p0h000⟩,⟨_,p0h001⟩⟩
    ⟨⟨_,p0h010⟩,⟨_,p0h011⟩⟩
    ⟨⟨_,p0h020⟩,⟨_,p0h021⟩⟩
    ⟨⟨_,p0h030⟩,⟨_,p0h031⟩⟩
    ⟨⟨_,p0h040⟩,⟨_,p0h041⟩⟩
    ⟨⟨_,p0h050⟩,⟨_,p0h051⟩⟩
    ⟨⟨_,p0h060⟩,⟨_,p0h061⟩⟩
    ⟨⟨_,p0h070⟩,⟨_,p0h071⟩⟩
    ⟨⟨_,p0h110⟩,⟨_,p0h111⟩⟩
    ⟨⟨_,p0h120⟩,⟨_,p0h121⟩⟩
    ⟨⟨_,p0h130⟩,⟨_,p0h131⟩⟩
    ⟨⟨_,p0h140⟩,⟨_,p0h141⟩⟩
    ⟨⟨_,p0h150⟩,⟨_,p0h151⟩⟩
    ⟨⟨_,p0h160⟩,⟨_,p0h161⟩⟩
    ⟨⟨_,p0h170⟩,⟨_,p0h171⟩⟩
    ⟨⟨_,p0h220⟩,⟨_,p0h221⟩⟩
    ⟨⟨_,p0h230⟩,⟨_,p0h231⟩⟩
    ⟨⟨_,p0h240⟩,⟨_,p0h241⟩⟩
    ⟨⟨_,p0h250⟩,⟨_,p0h251⟩⟩
    ⟨⟨_,p0h260⟩,⟨_,p0h261⟩⟩
    ⟨⟨_,p0h270⟩,⟨_,p0h271⟩⟩
    ⟨⟨_,p0h330⟩,⟨_,p0h331⟩⟩
    ⟨⟨_,p0h340⟩,⟨_,p0h341⟩⟩
    ⟨⟨_,p0h350⟩,⟨_,p0h351⟩⟩
    ⟨⟨_,p0h360⟩,⟨_,p0h361⟩⟩
    ⟨⟨_,p0h370⟩,⟨_,p0h371⟩⟩
    ⟨⟨_,p0h440⟩,⟨_,p0h441⟩⟩
    ⟨⟨_,p0h450⟩,⟨_,p0h451⟩⟩
    ⟨⟨_,p0h460⟩,⟨_,p0h461⟩⟩
    ⟨⟨_,p0h470⟩,⟨_,p0h471⟩⟩
    ⟨⟨_,p0h550⟩,⟨_,p0h551⟩⟩
    ⟨⟨_,p0h560⟩,⟨_,p0h561⟩⟩
    ⟨⟨_,p0h570⟩,⟨_,p0h571⟩⟩
    ⟨⟨_,p0h660⟩,⟨_,p0h661⟩⟩
    ⟨⟨_,p0h670⟩,⟨_,p0h671⟩⟩
    ⟨⟨_,p0h770⟩,⟨_,p0h771⟩⟩

private theorem p1h000 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 false (0,false) (0,false)) := by
  decide +kernel

private theorem p1h001 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node false (.node false (.node false (.node false .leaf .leaf) (.node true (.node true .leaf .leaf) .leaf)) (.node false (.node true (.node true .leaf .leaf) .leaf) (.node true (.node true .leaf .leaf) .leaf))) (.node true (.node false (.node true (.node true .leaf .leaf) .leaf) (.node true (.node true .leaf .leaf) .leaf)) .leaf)) (.node true (.node true (.node false (.node true (.node true .leaf .leaf) .leaf) (.node true .leaf .leaf)) .leaf) .leaf)) (.node true .leaf .leaf)) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p1 true (0,false) (0,false)) := by
  decide +kernel

private theorem p1h010 :
    RaySign.check .leaf (form p1 false (0,false) (0,true)) := by
  decide +kernel

private theorem p1h011 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node true (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false .leaf .leaf))) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) (.node false (.node false (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf (.node false .leaf .leaf))))) .leaf) .leaf)) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) (form p1 true (0,false) (0,true)) := by
  decide +kernel

private theorem p1h020 :
    RaySign.check .leaf (form p1 false (0,false) (1,false)) := by
  decide +kernel

private theorem p1h021 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node true (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) (.node true .leaf (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf))) (.node false .leaf .leaf)) (.node false .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)))))) .leaf) (form p1 true (0,false) (1,false)) := by
  decide +kernel

private theorem p1h030 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node true (.node false (.node true (.node false (.node true .leaf (.node false .leaf (.node true .leaf (.node true .leaf .leaf)))) (.node true .leaf (.node false (.node true .leaf (.node false (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf)) .leaf))) (.node false .leaf (.node true (.node false (.node true (.node false (.node true (.node false (.node false .leaf .leaf) (.node true .leaf .leaf)) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf))) (.node true .leaf .leaf)) (.node false .leaf (.node true (.node false .leaf (.node true .leaf (.node true .leaf .leaf))) .leaf))) (.node true .leaf (.node false (.node false (.node false (.node true (.node true .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf) (.node true .leaf .leaf)) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 false (0,false) (1,true)) := by
  decide +kernel

private theorem p1h031 :
    RaySign.check (.node true (.node true (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p1 true (0,false) (1,true)) := by
  decide +kernel

private theorem p1h040 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node false .leaf (.node false .leaf (.node false (.node true .leaf .leaf) (.node true (.node true .leaf .leaf) .leaf)))) (.node true (.node true .leaf .leaf) .leaf)) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) (.node true (.node true .leaf .leaf) .leaf)) .leaf) (form p1 false (0,false) (2,false)) := by
  decide +kernel

private theorem p1h041 :
    RaySign.check .leaf (form p1 true (0,false) (2,false)) := by
  decide +kernel

private theorem p1h050 :
    RaySign.check (.node true (.node true (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) (.node false (.node true .leaf .leaf) (.node true .leaf .leaf))) (.node true .leaf .leaf)) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) (.node false .leaf .leaf)) .leaf) (.node false (.node false (.node false (.node true .leaf (.node false (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf)) (form p1 false (0,false) (2,true)) := by
  decide +kernel

private theorem p1h051 :
    RaySign.check .leaf (form p1 true (0,false) (2,true)) := by
  decide +kernel

private theorem p1h060 :
    RaySign.check .leaf (form p1 false (0,false) (3,false)) := by
  decide +kernel

private theorem p1h061 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) (.node true .leaf (.node false .leaf (.node true (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)))))) .leaf)))) .leaf) (form p1 true (0,false) (3,false)) := by
  decide +kernel

private theorem p1h070 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node false (.node false .leaf (.node true .leaf (.node true (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf))) (.node true .leaf (.node true (.node false (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf))) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) (.node true (.node false .leaf (.node true (.node false .leaf (.node false .leaf (.node true .leaf .leaf))) .leaf)) .leaf)) (.node true .leaf (.node true (.node true .leaf .leaf) .leaf))) .leaf) .leaf) (.node true (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (form p1 false (0,false) (3,true)) := by
  decide +kernel

private theorem p1h071 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 true (0,false) (3,true)) := by
  decide +kernel

private theorem p1h110 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 false (0,true) (0,true)) := by
  decide +kernel

private theorem p1h111 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 true (0,true) (0,true)) := by
  decide +kernel

private theorem p1h120 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node true (.node false (.node true (.node false (.node true .leaf (.node false .leaf (.node false .leaf (.node true .leaf (.node true .leaf .leaf))))) (.node true .leaf (.node false (.node true .leaf (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf)) .leaf))) (.node false .leaf (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf))) .leaf) (.node false .leaf (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true .leaf .leaf) (.node true .leaf (.node true .leaf (.node true (.node false .leaf .leaf) .leaf))))))) (.node false (.node true .leaf (.node true .leaf (.node false (.node true .leaf (.node true .leaf .leaf)) .leaf))) .leaf)) (.node false .leaf (.node false (.node false .leaf .leaf) .leaf))) .leaf) (.node true (.node true (.node false .leaf (.node false (.node false .leaf .leaf) .leaf)) (.node false .leaf (.node false (.node false (.node true (.node false .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf))) .leaf)) .leaf) (.node false (.node false (.node true .leaf (.node true .leaf (.node false (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf) .leaf))) .leaf) .leaf)) (form p1 false (0,true) (1,false)) := by
  decide +kernel

private theorem p1h121 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node false (.node true (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 true (0,true) (1,false)) := by
  decide +kernel

private theorem p1h130 :
    RaySign.check .leaf (form p1 false (0,true) (1,true)) := by
  decide +kernel

private theorem p1h131 :
    RaySign.check (.node false (.node true (.node true (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf))) (.node false .leaf .leaf)) (.node false (.node false (.node true (.node false .leaf .leaf) (.node false .leaf (.node false .leaf (.node false .leaf .leaf)))) .leaf) .leaf)) (.node true (.node true (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf)) (form p1 true (0,true) (1,true)) := by
  decide +kernel

private theorem p1h140 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) (form p1 false (0,true) (2,false)) := by
  decide +kernel

private theorem p1h141 :
    RaySign.check .leaf (form p1 true (0,true) (2,false)) := by
  decide +kernel

private theorem p1h150 :
    RaySign.check (.node false (.node false (.node false (.node false (.node true (.node false (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 false (0,true) (2,true)) := by
  decide +kernel

private theorem p1h151 :
    RaySign.check .leaf (form p1 true (0,true) (2,true)) := by
  decide +kernel

private theorem p1h160 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node false (.node true (.node true .leaf (.node false .leaf (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf))) (.node false .leaf (.node true (.node false (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 false (0,true) (3,false)) := by
  decide +kernel

private theorem p1h161 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (form p1 true (0,true) (3,false)) := by
  decide +kernel

private theorem p1h170 :
    RaySign.check .leaf (form p1 false (0,true) (3,true)) := by
  decide +kernel

private theorem p1h171 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) (.node true (.node true (.node false .leaf (.node true .leaf (.node false .leaf (.node true (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf)))) .leaf) .leaf)) (form p1 true (0,true) (3,true)) := by
  decide +kernel

private theorem p1h220 :
    RaySign.check .leaf (form p1 false (1,false) (1,false)) := by
  decide +kernel

private theorem p1h221 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (form p1 true (1,false) (1,false)) := by
  decide +kernel

private theorem p1h230 :
    RaySign.check .leaf (form p1 false (1,false) (1,true)) := by
  decide +kernel

private theorem p1h231 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) (.node true (.node true .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node true (.node true .leaf .leaf) .leaf))))))) .leaf)) .leaf) (.node false (.node true .leaf (.node false (.node true .leaf (.node false (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf .leaf)))) .leaf)) .leaf)) .leaf)) (form p1 true (1,false) (1,true)) := by
  decide +kernel

private theorem p1h240 :
    RaySign.check .leaf (form p1 false (1,false) (2,false)) := by
  decide +kernel

private theorem p1h241 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node true (.node false .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf) (.node false (.node true (.node false .leaf (.node false .leaf .leaf)) .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) .leaf) (.node true (.node true (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) (form p1 true (1,false) (2,false)) := by
  decide +kernel

private theorem p1h250 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) (.node true .leaf .leaf)) .leaf) (.node false .leaf (.node false .leaf (.node true .leaf (.node true .leaf .leaf))))) (.node true .leaf (.node false (.node false (.node true .leaf (.node false (.node true (.node true .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf))) .leaf) .leaf)) .leaf) .leaf))) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p1 false (1,false) (2,true)) := by
  decide +kernel

private theorem p1h251 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node false (.node false (.node false (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node true (.node true (.node false .leaf (.node false .leaf (.node true .leaf .leaf))) .leaf) .leaf)) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) (form p1 true (1,false) (2,true)) := by
  decide +kernel

private theorem p1h260 :
    RaySign.check (.node false (.node false (.node false (.node false (.node true (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 false (1,false) (3,false)) := by
  decide +kernel

private theorem p1h261 :
    RaySign.check .leaf (form p1 true (1,false) (3,false)) := by
  decide +kernel

private theorem p1h270 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 false (1,false) (3,true)) := by
  decide +kernel

private theorem p1h271 :
    RaySign.check (.node true .leaf (.node true .leaf (.node true .leaf (.node false (.node true .leaf (.node false (.node false .leaf (.node true .leaf (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)))) .leaf)) .leaf)))) (form p1 true (1,false) (3,true)) := by
  decide +kernel

private theorem p1h330 :
    RaySign.check .leaf (form p1 false (1,true) (1,true)) := by
  decide +kernel

private theorem p1h331 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node false .leaf (.node false (.node true .leaf .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) (form p1 true (1,true) (1,true)) := by
  decide +kernel

private theorem p1h340 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node true .leaf (.node false .leaf .leaf)) (.node true (.node false .leaf (.node false .leaf (.node false (.node true .leaf .leaf) .leaf))) (.node false .leaf (.node false .leaf (.node true (.node false .leaf .leaf) .leaf))))) (.node true .leaf (.node true .leaf (.node false (.node true .leaf .leaf) .leaf)))) (.node false .leaf .leaf)) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) (.node true .leaf (.node true .leaf (.node false .leaf (.node false (.node true .leaf (.node false .leaf (.node true .leaf .leaf))) .leaf))))) .leaf) (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf)) .leaf) (.node false (.node true .leaf (.node false (.node true (.node false .leaf (.node false .leaf (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)))) .leaf) .leaf)) .leaf)) .leaf) (.node false .leaf (.node true (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf))) (form p1 false (1,true) (2,false)) := by
  decide +kernel

private theorem p1h341 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node true (.node false (.node false (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 true (1,true) (2,false)) := by
  decide +kernel

private theorem p1h350 :
    RaySign.check .leaf (form p1 false (1,true) (2,true)) := by
  decide +kernel

private theorem p1h351 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf)) .leaf) (.node true .leaf (.node true (.node false .leaf (.node true .leaf (.node false (.node false .leaf .leaf) .leaf))) (.node false .leaf .leaf)))) .leaf) (.node true (.node true (.node true .leaf (.node true (.node true .leaf .leaf) .leaf)) .leaf) .leaf)) (form p1 true (1,true) (2,true)) := by
  decide +kernel

private theorem p1h360 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 false (1,true) (3,false)) := by
  decide +kernel

private theorem p1h361 :
    RaySign.check (.node true .leaf (.node true .leaf (.node true .leaf (.node false (.node true .leaf (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf)) .leaf)))) (form p1 true (1,true) (3,false)) := by
  decide +kernel

private theorem p1h370 :
    RaySign.check (.node false (.node false (.node false (.node false (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) (form p1 false (1,true) (3,true)) := by
  decide +kernel

private theorem p1h371 :
    RaySign.check .leaf (form p1 true (1,true) (3,true)) := by
  decide +kernel

private theorem p1h440 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 false (2,false) (2,false)) := by
  decide +kernel

private theorem p1h441 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node false .leaf (.node false (.node true (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true .leaf .leaf) .leaf)) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) (form p1 true (2,false) (2,false)) := by
  decide +kernel

private theorem p1h450 :
    RaySign.check .leaf (form p1 false (2,false) (2,true)) := by
  decide +kernel

private theorem p1h451 :
    RaySign.check (.node true (.node false (.node false (.node false (.node true (.node false (.node false (.node true (.node false (.node false (.node true .leaf .leaf) (.node true .leaf (.node false .leaf .leaf))) .leaf) .leaf) .leaf) .leaf) (.node false (.node false (.node true (.node false .leaf (.node false .leaf (.node true .leaf .leaf))) .leaf) (.node true (.node true .leaf .leaf) .leaf)) .leaf)) (.node true (.node true (.node true (.node false .leaf (.node true .leaf (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf))) (.node false .leaf .leaf)) .leaf) .leaf)) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) (.node true (.node true (.node true .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node true .leaf (.node true .leaf (.node true .leaf .leaf))))))))) .leaf) .leaf)) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (form p1 true (2,false) (2,true)) := by
  decide +kernel

private theorem p1h460 :
    RaySign.check (.node true .leaf .leaf) (form p1 false (2,false) (3,false)) := by
  decide +kernel

private theorem p1h461 :
    RaySign.check (.node true (.node false (.node false (.node false (.node true (.node false (.node true .leaf .leaf) .leaf) (.node false (.node false .leaf (.node true .leaf (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf))) .leaf)) .leaf) (.node true (.node true .leaf .leaf) .leaf)) (.node true (.node false (.node true (.node true .leaf (.node false (.node true .leaf (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf)) .leaf)) .leaf) .leaf) .leaf)) (.node false (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (form p1 true (2,false) (3,false)) := by
  decide +kernel

private theorem p1h470 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true .leaf (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true (.node false (.node true .leaf (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf .leaf))))) .leaf) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 false (2,false) (3,true)) := by
  decide +kernel

private theorem p1h471 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 true (2,false) (3,true)) := by
  decide +kernel

private theorem p1h550 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 false (2,true) (2,true)) := by
  decide +kernel

private theorem p1h551 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf)) (.node true (.node true (.node false (.node true (.node true .leaf .leaf) .leaf) (.node true .leaf .leaf)) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 true (2,true) (2,true)) := by
  decide +kernel

private theorem p1h560 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node true .leaf (.node false .leaf (.node false (.node true .leaf .leaf) (.node true (.node true .leaf (.node true .leaf (.node false (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf))) .leaf)))) .leaf) .leaf) (.node false .leaf .leaf)) .leaf) (.node true (.node true (.node false .leaf .leaf) (.node false (.node false .leaf (.node false .leaf (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf))) .leaf)) .leaf)) .leaf) .leaf) (form p1 false (2,true) (3,false)) := by
  decide +kernel

private theorem p1h561 :
    RaySign.check (.node true (.node true (.node true (.node true (.node true (.node false (.node false (.node false (.node false (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 true (2,true) (3,false)) := by
  decide +kernel

private theorem p1h570 :
    RaySign.check .leaf (form p1 false (2,true) (3,true)) := by
  decide +kernel

private theorem p1h571 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) (.node true (.node true .leaf (.node false .leaf (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf))) .leaf)) (form p1 true (2,true) (3,true)) := by
  decide +kernel

private theorem p1h660 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 false (3,false) (3,false)) := by
  decide +kernel

private theorem p1h661 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node true (.node false (.node false (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 true (3,false) (3,false)) := by
  decide +kernel

private theorem p1h670 :
    RaySign.check .leaf (form p1 false (3,false) (3,true)) := by
  decide +kernel

private theorem p1h671 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node true (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) (.node true (.node true .leaf .leaf) .leaf)) .leaf) (.node true (.node true (.node true (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) (.node false (.node false (.node true .leaf (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf (.node false .leaf .leaf)))))) .leaf) .leaf)) .leaf) (form p1 true (3,false) (3,true)) := by
  decide +kernel

private theorem p1h770 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 false (3,true) (3,true)) := by
  decide +kernel

private theorem p1h771 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p1 true (3,true) (3,true)) := by
  decide +kernel

theorem p1checked : Checked p1 :=
  checked_of_pass
    ⟨⟨_,p1h000⟩,⟨_,p1h001⟩⟩
    ⟨⟨_,p1h010⟩,⟨_,p1h011⟩⟩
    ⟨⟨_,p1h020⟩,⟨_,p1h021⟩⟩
    ⟨⟨_,p1h030⟩,⟨_,p1h031⟩⟩
    ⟨⟨_,p1h040⟩,⟨_,p1h041⟩⟩
    ⟨⟨_,p1h050⟩,⟨_,p1h051⟩⟩
    ⟨⟨_,p1h060⟩,⟨_,p1h061⟩⟩
    ⟨⟨_,p1h070⟩,⟨_,p1h071⟩⟩
    ⟨⟨_,p1h110⟩,⟨_,p1h111⟩⟩
    ⟨⟨_,p1h120⟩,⟨_,p1h121⟩⟩
    ⟨⟨_,p1h130⟩,⟨_,p1h131⟩⟩
    ⟨⟨_,p1h140⟩,⟨_,p1h141⟩⟩
    ⟨⟨_,p1h150⟩,⟨_,p1h151⟩⟩
    ⟨⟨_,p1h160⟩,⟨_,p1h161⟩⟩
    ⟨⟨_,p1h170⟩,⟨_,p1h171⟩⟩
    ⟨⟨_,p1h220⟩,⟨_,p1h221⟩⟩
    ⟨⟨_,p1h230⟩,⟨_,p1h231⟩⟩
    ⟨⟨_,p1h240⟩,⟨_,p1h241⟩⟩
    ⟨⟨_,p1h250⟩,⟨_,p1h251⟩⟩
    ⟨⟨_,p1h260⟩,⟨_,p1h261⟩⟩
    ⟨⟨_,p1h270⟩,⟨_,p1h271⟩⟩
    ⟨⟨_,p1h330⟩,⟨_,p1h331⟩⟩
    ⟨⟨_,p1h340⟩,⟨_,p1h341⟩⟩
    ⟨⟨_,p1h350⟩,⟨_,p1h351⟩⟩
    ⟨⟨_,p1h360⟩,⟨_,p1h361⟩⟩
    ⟨⟨_,p1h370⟩,⟨_,p1h371⟩⟩
    ⟨⟨_,p1h440⟩,⟨_,p1h441⟩⟩
    ⟨⟨_,p1h450⟩,⟨_,p1h451⟩⟩
    ⟨⟨_,p1h460⟩,⟨_,p1h461⟩⟩
    ⟨⟨_,p1h470⟩,⟨_,p1h471⟩⟩
    ⟨⟨_,p1h550⟩,⟨_,p1h551⟩⟩
    ⟨⟨_,p1h560⟩,⟨_,p1h561⟩⟩
    ⟨⟨_,p1h570⟩,⟨_,p1h571⟩⟩
    ⟨⟨_,p1h660⟩,⟨_,p1h661⟩⟩
    ⟨⟨_,p1h670⟩,⟨_,p1h671⟩⟩
    ⟨⟨_,p1h770⟩,⟨_,p1h771⟩⟩

end KuramotoCore.Round12.Rays.Cell16

#print axioms KuramotoCore.Round12.Rays.Cell16.p0checked
#print axioms KuramotoCore.Round12.Rays.Cell16.p1checked
