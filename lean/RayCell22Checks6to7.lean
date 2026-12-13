import RaysChecklist
import RayCell22Data

namespace KuramotoCore.Round12.Rays.Cell22

set_option maxRecDepth 35000
set_option maxHeartbeats 30000000
set_option Elab.async false

private theorem p6h000 :
    RaySign.check .leaf (form p6 false (0,false) (0,false)) := by
  decide +kernel

private theorem p6h001 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node false .leaf (.node false .leaf (.node true .leaf .leaf))) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) (form p6 true (0,false) (0,false)) := by
  decide +kernel

private theorem p6h010 :
    RaySign.check .leaf (form p6 false (0,false) (0,true)) := by
  decide +kernel

private theorem p6h011 :
    RaySign.check (.node false (.node false (.node false (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf (.node false .leaf .leaf)))))))) (.node true (.node true (.node false (.node false .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf) (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf)) .leaf)) .leaf) (.node true (.node true (.node false .leaf (.node true (.node true .leaf (.node true .leaf .leaf)) .leaf)) .leaf) .leaf)) (form p6 true (0,false) (0,true)) := by
  decide +kernel

private theorem p6h020 :
    RaySign.check .leaf (form p6 false (0,false) (1,false)) := by
  decide +kernel

private theorem p6h021 :
    RaySign.check (.node true (.node true (.node true (.node false (.node true (.node false (.node false .leaf (.node true .leaf (.node false (.node false .leaf .leaf) .leaf))) .leaf) (.node false .leaf .leaf)) (.node true (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf) (form p6 true (0,false) (1,false)) := by
  decide +kernel

private theorem p6h030 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true .leaf (.node true (.node false .leaf (.node true .leaf (.node true .leaf .leaf))) (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)))) (.node true .leaf (.node true .leaf (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) (.node true .leaf .leaf)))))) (.node false .leaf (.node false .leaf (.node true .leaf .leaf)))) (.node true .leaf (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) (.node true .leaf .leaf)) (.node false (.node true .leaf (.node true .leaf .leaf)) (.node true .leaf (.node true .leaf .leaf)))))) .leaf) (.node false (.node true (.node false .leaf (.node true (.node false .leaf (.node false .leaf (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf))) .leaf)) .leaf) (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) (form p6 false (0,false) (1,true)) := by
  decide +kernel

private theorem p6h031 :
    RaySign.check (.node true (.node false (.node true (.node true (.node true (.node false (.node true .leaf (.node false (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf) (.node true .leaf .leaf))) (.node true .leaf (.node true .leaf (.node false .leaf .leaf)))) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node true .leaf (.node false .leaf .leaf))) (.node false (.node true (.node false (.node false .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf) (.node false (.node false .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf)) .leaf)) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf)) (.node false .leaf .leaf)) (form p6 true (0,false) (1,true)) := by
  decide +kernel

private theorem p6h040 :
    RaySign.check (.node false (.node true (.node true (.node true (.node true (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p6 false (0,false) (2,false)) := by
  decide +kernel

private theorem p6h041 :
    RaySign.check .leaf (form p6 true (0,false) (2,false)) := by
  decide +kernel

private theorem p6h050 :
    RaySign.check (.node true (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) (.node false (.node false (.node true .leaf (.node true .leaf (.node false (.node true .leaf (.node false (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf)) .leaf))) .leaf) .leaf)) (form p6 false (0,false) (2,true)) := by
  decide +kernel

private theorem p6h051 :
    RaySign.check (.node false (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf (.node false .leaf .leaf)))))))) .leaf) (form p6 true (0,false) (2,true)) := by
  decide +kernel

private theorem p6h060 :
    RaySign.check .leaf (form p6 false (0,false) (3,false)) := by
  decide +kernel

private theorem p6h061 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node true (.node true .leaf (.node false (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf) (.node false .leaf .leaf))) (.node true (.node true (.node false (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf)) .leaf) .leaf) (.node true .leaf (.node false (.node true (.node false .leaf (.node false .leaf .leaf)) .leaf) .leaf))) .leaf) .leaf) (.node false .leaf (.node false .leaf (.node true (.node true (.node false .leaf (.node false .leaf (.node true (.node true .leaf (.node false .leaf (.node true .leaf .leaf))) .leaf))) .leaf) .leaf)))) (form p6 true (0,false) (3,false)) := by
  decide +kernel

private theorem p6h070 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true .leaf (.node true .leaf .leaf)) (.node true .leaf (.node true (.node false (.node true .leaf (.node true (.node false .leaf .leaf) (.node false .leaf (.node false .leaf .leaf)))) .leaf) (.node false (.node false .leaf .leaf) .leaf)))) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) (.node false (.node false .leaf (.node true (.node false (.node false .leaf (.node true (.node false .leaf .leaf) (.node true (.node false .leaf .leaf) .leaf))) (.node false (.node true .leaf (.node true .leaf .leaf)) .leaf)) .leaf)) .leaf)) .leaf) .leaf) (.node false .leaf (.node true (.node true .leaf (.node true .leaf .leaf)) .leaf))) .leaf) (form p6 false (0,false) (3,true)) := by
  decide +kernel

private theorem p6h071 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false .leaf (.node false (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p6 true (0,false) (3,true)) := by
  decide +kernel

private theorem p6h110 :
    RaySign.check .leaf (form p6 false (0,true) (0,true)) := by
  decide +kernel

private theorem p6h111 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf) (.node false .leaf (.node false (.node true .leaf .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) (form p6 true (0,true) (0,true)) := by
  decide +kernel

private theorem p6h120 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)))) .leaf) (.node true (.node true .leaf .leaf) (.node false (.node false .leaf .leaf) .leaf))) .leaf) (.node false .leaf (.node false (.node true (.node false (.node false (.node true .leaf .leaf) (.node true .leaf (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf))) (.node false (.node true .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf)) .leaf) .leaf))) .leaf) (.node false (.node true .leaf (.node false .leaf (.node true (.node false (.node true .leaf (.node false .leaf (.node true (.node false .leaf .leaf) .leaf))) .leaf) .leaf))) .leaf)) .leaf) (.node true (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (form p6 false (0,true) (1,false)) := by
  decide +kernel

private theorem p6h121 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node true (.node false (.node false .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p6 true (0,true) (1,false)) := by
  decide +kernel

private theorem p6h130 :
    RaySign.check .leaf (form p6 false (0,true) (1,true)) := by
  decide +kernel

private theorem p6h131 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true .leaf (.node false (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) (.node false (.node true (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf)) .leaf) .leaf) (form p6 true (0,true) (1,true)) := by
  decide +kernel

private theorem p6h140 :
    RaySign.check (.node false (.node false (.node false (.node false (.node true (.node false (.node true .leaf .leaf) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) (.node true (.node true .leaf .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (form p6 false (0,true) (2,false)) := by
  decide +kernel

private theorem p6h141 :
    RaySign.check (.node true .leaf (.node true .leaf (.node true .leaf (.node false (.node true .leaf (.node false (.node true .leaf (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf .leaf))))) .leaf)) .leaf)))) (form p6 true (0,true) (2,false)) := by
  decide +kernel

private theorem p6h150 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) (.node false .leaf .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf)) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) (form p6 false (0,true) (2,true)) := by
  decide +kernel

private theorem p6h151 :
    RaySign.check .leaf (form p6 true (0,true) (2,true)) := by
  decide +kernel

private theorem p6h160 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node false (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) (.node false .leaf (.node true (.node false .leaf (.node true .leaf (.node false (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) (.node true .leaf .leaf)))) .leaf))) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) (form p6 false (0,true) (3,false)) := by
  decide +kernel

private theorem p6h161 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false .leaf .leaf) (.node false (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p6 true (0,true) (3,false)) := by
  decide +kernel

private theorem p6h170 :
    RaySign.check .leaf (form p6 false (0,true) (3,true)) := by
  decide +kernel

private theorem p6h171 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) (.node false (.node false .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf)) (.node true (.node false .leaf .leaf) (.node false .leaf (.node false .leaf .leaf)))) (.node true (.node true .leaf .leaf) .leaf)) (.node true (.node true (.node true (.node true (.node false (.node true .leaf (.node false (.node false .leaf (.node true .leaf .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) (form p6 true (0,true) (3,true)) := by
  decide +kernel

private theorem p6h220 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p6 false (1,false) (1,false)) := by
  decide +kernel

private theorem p6h221 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) (.node false .leaf .leaf)) (.node true (.node false .leaf .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) .leaf) .leaf) (form p6 true (1,false) (1,false)) := by
  decide +kernel

private theorem p6h230 :
    RaySign.check .leaf (form p6 false (1,false) (1,true)) := by
  decide +kernel

private theorem p6h231 :
    RaySign.check (.node true (.node false (.node true (.node true (.node true .leaf (.node false .leaf (.node false .leaf (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf)))) (.node true (.node false (.node false (.node false (.node false .leaf (.node false (.node true .leaf .leaf) (.node true .leaf .leaf))) .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf))) (.node false .leaf .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (.node false (.node false (.node false (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf)) (form p6 true (1,false) (1,true)) := by
  decide +kernel

private theorem p6h240 :
    RaySign.check .leaf (form p6 false (1,false) (2,false)) := by
  decide +kernel

private theorem p6h241 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true (.node false .leaf .leaf) (.node false (.node true (.node false .leaf (.node false .leaf (.node true .leaf .leaf))) .leaf) .leaf)) .leaf)) .leaf) (.node false (.node false (.node true .leaf (.node true .leaf (.node true .leaf (.node false .leaf (.node true .leaf (.node false .leaf (.node false .leaf .leaf))))))) .leaf) .leaf)) (.node true .leaf .leaf)) (form p6 true (1,false) (2,false)) := by
  decide +kernel

private theorem p6h250 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true .leaf (.node true (.node false .leaf (.node true .leaf (.node true (.node false .leaf .leaf) .leaf))) .leaf)) (.node true .leaf (.node true (.node false (.node true .leaf (.node true .leaf .leaf)) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p6 false (1,false) (2,true)) := by
  decide +kernel

private theorem p6h251 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node false (.node false (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) (.node true (.node true (.node false (.node true .leaf (.node false .leaf (.node false .leaf .leaf))) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) (form p6 true (1,false) (2,true)) := by
  decide +kernel

private theorem p6h260 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) (.node false .leaf (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf))) .leaf)) .leaf) .leaf) (.node false .leaf (.node false .leaf (.node true (.node true (.node true .leaf (.node true .leaf .leaf)) .leaf) .leaf)))) .leaf) (form p6 false (1,false) (3,false)) := by
  decide +kernel

private theorem p6h261 :
    RaySign.check .leaf (form p6 true (1,false) (3,false)) := by
  decide +kernel

private theorem p6h270 :
    RaySign.check (.node false (.node false (.node false (.node false (.node true (.node true (.node false (.node true (.node false .leaf (.node false (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (form p6 false (1,false) (3,true)) := by
  decide +kernel

private theorem p6h271 :
    RaySign.check (.node true .leaf (.node false (.node false (.node false .leaf (.node true .leaf (.node false (.node false .leaf .leaf) .leaf))) .leaf) .leaf)) (form p6 true (1,false) (3,true)) := by
  decide +kernel

private theorem p6h330 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p6 false (1,true) (1,true)) := by
  decide +kernel

private theorem p6h331 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf) (.node true .leaf .leaf)) (.node true .leaf .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node false (.node false (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) (.node false .leaf .leaf))) (.node true (.node true (.node true (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) (form p6 true (1,true) (1,true)) := by
  decide +kernel

private theorem p6h340 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node false (.node true (.node false (.node true .leaf (.node true .leaf (.node false .leaf (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf)))) (.node true .leaf (.node true .leaf .leaf))) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) (.node false (.node false .leaf (.node false .leaf (.node true (.node false .leaf (.node true .leaf (.node false .leaf (.node true .leaf (.node true .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf))))))) (.node false .leaf .leaf)))) (.node true .leaf .leaf))) .leaf) (.node true .leaf (.node true .leaf (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf)))) .leaf) (.node false .leaf (.node false .leaf (.node true (.node true (.node true .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)))))))) .leaf) .leaf)))) (form p6 false (1,true) (2,false)) := by
  decide +kernel

private theorem p6h341 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node false .leaf (.node false (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p6 true (1,true) (2,false)) := by
  decide +kernel

private theorem p6h350 :
    RaySign.check (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) (form p6 false (1,true) (2,true)) := by
  decide +kernel

private theorem p6h351 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node false .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)))) .leaf) .leaf) .leaf) (.node false .leaf (.node false .leaf (.node true (.node true (.node true (.node true .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf)))) (form p6 true (1,true) (2,true)) := by
  decide +kernel

private theorem p6h360 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node true (.node true (.node false (.node false (.node false (.node true .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf) (.node true .leaf (.node false (.node false .leaf .leaf) .leaf))) .leaf) .leaf) (.node false (.node true .leaf (.node false .leaf (.node false .leaf .leaf))) .leaf)) (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) (form p6 false (1,true) (3,false)) := by
  decide +kernel

private theorem p6h361 :
    RaySign.check .leaf (form p6 true (1,true) (3,false)) := by
  decide +kernel

private theorem p6h370 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node false (.node true (.node true (.node false .leaf (.node false .leaf .leaf)) (.node false .leaf (.node false .leaf .leaf))) .leaf) (.node false (.node true (.node true .leaf .leaf) .leaf) .leaf)) (.node false .leaf .leaf)) .leaf) (.node true (.node true .leaf .leaf) .leaf)) .leaf) (.node true (.node true (.node true (.node true (.node false (.node true .leaf (.node false (.node false .leaf (.node false (.node true .leaf .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) (form p6 false (1,true) (3,true)) := by
  decide +kernel

private theorem p6h371 :
    RaySign.check .leaf (form p6 true (1,true) (3,true)) := by
  decide +kernel

private theorem p6h440 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p6 false (2,false) (2,false)) := by
  decide +kernel

private theorem p6h441 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node false .leaf (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf (.node false .leaf .leaf))) .leaf) .leaf))) (.node true .leaf .leaf)) (.node false .leaf .leaf)) .leaf) .leaf) (form p6 true (2,false) (2,false)) := by
  decide +kernel

private theorem p6h450 :
    RaySign.check .leaf (form p6 false (2,false) (2,true)) := by
  decide +kernel

private theorem p6h451 :
    RaySign.check (.node true (.node true (.node true (.node false (.node true (.node false (.node true .leaf (.node false (.node false (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) (.node false (.node false .leaf .leaf) .leaf)) (.node true .leaf (.node false (.node true (.node false (.node true (.node false .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf) .leaf) .leaf) .leaf))) .leaf) (.node false (.node false (.node true .leaf (.node false (.node false (.node false (.node true (.node false (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) (.node false .leaf .leaf)) (form p6 true (2,false) (2,true)) := by
  decide +kernel

private theorem p6h460 :
    RaySign.check (.node true (.node true .leaf .leaf) .leaf) (form p6 false (2,false) (3,false)) := by
  decide +kernel

private theorem p6h461 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node false (.node true (.node false .leaf (.node true (.node false .leaf .leaf) (.node false (.node true (.node false .leaf (.node false .leaf .leaf)) .leaf) .leaf))) .leaf) .leaf)) (.node true (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.node true .leaf .leaf)) (form p6 true (2,false) (3,false)) := by
  decide +kernel

private theorem p6h470 :
    RaySign.check (.node true (.node true (.node false (.node true (.node true (.node false .leaf .leaf) (.node false (.node false (.node false (.node true (.node false .leaf (.node true .leaf (.node false (.node true (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p6 false (2,false) (3,true)) := by
  decide +kernel

private theorem p6h471 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p6 true (2,false) (3,true)) := by
  decide +kernel

private theorem p6h550 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p6 false (2,true) (2,true)) := by
  decide +kernel

private theorem p6h551 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node false (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)) (.node false (.node true .leaf .leaf) .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p6 true (2,true) (2,true)) := by
  decide +kernel

private theorem p6h560 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node true .leaf (.node true .leaf .leaf)) (.node true .leaf (.node true (.node false (.node false (.node true .leaf (.node false (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf)) .leaf) .leaf) .leaf))) .leaf) .leaf) (.node true (.node true .leaf (.node false .leaf (.node false (.node true .leaf (.node false .leaf (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf))) .leaf))) (.node true (.node false .leaf .leaf) .leaf))) .leaf) (.node false (.node false (.node true (.node true .leaf (.node false .leaf (.node false .leaf .leaf))) (.node true (.node false .leaf (.node false (.node true (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf)) .leaf) .leaf)) (form p6 false (2,true) (3,false)) := by
  decide +kernel

private theorem p6h561 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node true (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) .leaf) .leaf) (form p6 true (2,true) (3,false)) := by
  decide +kernel

private theorem p6h570 :
    RaySign.check .leaf (form p6 false (2,true) (3,true)) := by
  decide +kernel

private theorem p6h571 :
    RaySign.check (.node true (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) (.node true (.node false (.node true .leaf (.node false .leaf (.node false (.node false .leaf .leaf) .leaf))) .leaf) (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf))) .leaf) (.node false (.node false (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf)) (.node false .leaf .leaf)) (form p6 true (2,true) (3,true)) := by
  decide +kernel

private theorem p6h660 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node true (.node true (.node true (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p6 false (3,false) (3,false)) := by
  decide +kernel

private theorem p6h661 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p6 true (3,false) (3,false)) := by
  decide +kernel

private theorem p6h670 :
    RaySign.check .leaf (form p6 false (3,false) (3,true)) := by
  decide +kernel

private theorem p6h671 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node false (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node false (.node true (.node false .leaf (.node false .leaf (.node false (.node true .leaf .leaf) .leaf))) .leaf) .leaf)) .leaf) (.node true (.node true (.node true (.node false .leaf (.node true (.node false .leaf (.node false (.node true .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf)) .leaf)) .leaf) .leaf) .leaf)) .leaf) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) (form p6 true (3,false) (3,true)) := by
  decide +kernel

private theorem p6h770 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p6 false (3,true) (3,true)) := by
  decide +kernel

private theorem p6h771 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node false .leaf (.node false .leaf (.node true .leaf (.node false .leaf .leaf)))) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p6 true (3,true) (3,true)) := by
  decide +kernel

theorem p6checked : Checked p6 :=
  checked_of_pass
    ⟨⟨_,p6h000⟩,⟨_,p6h001⟩⟩
    ⟨⟨_,p6h010⟩,⟨_,p6h011⟩⟩
    ⟨⟨_,p6h020⟩,⟨_,p6h021⟩⟩
    ⟨⟨_,p6h030⟩,⟨_,p6h031⟩⟩
    ⟨⟨_,p6h040⟩,⟨_,p6h041⟩⟩
    ⟨⟨_,p6h050⟩,⟨_,p6h051⟩⟩
    ⟨⟨_,p6h060⟩,⟨_,p6h061⟩⟩
    ⟨⟨_,p6h070⟩,⟨_,p6h071⟩⟩
    ⟨⟨_,p6h110⟩,⟨_,p6h111⟩⟩
    ⟨⟨_,p6h120⟩,⟨_,p6h121⟩⟩
    ⟨⟨_,p6h130⟩,⟨_,p6h131⟩⟩
    ⟨⟨_,p6h140⟩,⟨_,p6h141⟩⟩
    ⟨⟨_,p6h150⟩,⟨_,p6h151⟩⟩
    ⟨⟨_,p6h160⟩,⟨_,p6h161⟩⟩
    ⟨⟨_,p6h170⟩,⟨_,p6h171⟩⟩
    ⟨⟨_,p6h220⟩,⟨_,p6h221⟩⟩
    ⟨⟨_,p6h230⟩,⟨_,p6h231⟩⟩
    ⟨⟨_,p6h240⟩,⟨_,p6h241⟩⟩
    ⟨⟨_,p6h250⟩,⟨_,p6h251⟩⟩
    ⟨⟨_,p6h260⟩,⟨_,p6h261⟩⟩
    ⟨⟨_,p6h270⟩,⟨_,p6h271⟩⟩
    ⟨⟨_,p6h330⟩,⟨_,p6h331⟩⟩
    ⟨⟨_,p6h340⟩,⟨_,p6h341⟩⟩
    ⟨⟨_,p6h350⟩,⟨_,p6h351⟩⟩
    ⟨⟨_,p6h360⟩,⟨_,p6h361⟩⟩
    ⟨⟨_,p6h370⟩,⟨_,p6h371⟩⟩
    ⟨⟨_,p6h440⟩,⟨_,p6h441⟩⟩
    ⟨⟨_,p6h450⟩,⟨_,p6h451⟩⟩
    ⟨⟨_,p6h460⟩,⟨_,p6h461⟩⟩
    ⟨⟨_,p6h470⟩,⟨_,p6h471⟩⟩
    ⟨⟨_,p6h550⟩,⟨_,p6h551⟩⟩
    ⟨⟨_,p6h560⟩,⟨_,p6h561⟩⟩
    ⟨⟨_,p6h570⟩,⟨_,p6h571⟩⟩
    ⟨⟨_,p6h660⟩,⟨_,p6h661⟩⟩
    ⟨⟨_,p6h670⟩,⟨_,p6h671⟩⟩
    ⟨⟨_,p6h770⟩,⟨_,p6h771⟩⟩

private theorem p7h000 :
    RaySign.check .leaf (form p7 false (0,false) (0,false)) := by
  decide +kernel

private theorem p7h001 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node false .leaf .leaf) (.node true .leaf .leaf)) .leaf) (.node false .leaf .leaf)) (.node true (.node false .leaf .leaf) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf))) (.node true (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf)) .leaf) (.node true .leaf .leaf)) (form p7 true (0,false) (0,false)) := by
  decide +kernel

private theorem p7h010 :
    RaySign.check .leaf (form p7 false (0,false) (0,true)) := by
  decide +kernel

private theorem p7h011 :
    RaySign.check (.node true (.node true (.node false (.node true (.node true (.node false (.node false .leaf .leaf) (.node false .leaf .leaf)) (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) (.node true .leaf .leaf)) .leaf)) .leaf) (.node true (.node true .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)))))))) .leaf)) .leaf) (.node false (.node false (.node true .leaf (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf))) .leaf) .leaf)) (form p7 true (0,false) (0,true)) := by
  decide +kernel

private theorem p7h020 :
    RaySign.check .leaf (form p7 false (0,false) (1,false)) := by
  decide +kernel

private theorem p7h021 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) (.node false .leaf (.node true .leaf .leaf))) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) (form p7 true (0,false) (1,false)) := by
  decide +kernel

private theorem p7h030 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node false .leaf (.node false (.node true .leaf .leaf) (.node false .leaf .leaf))) (.node false .leaf (.node false .leaf (.node true (.node true (.node false (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf) (.node true .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)))) (.node false .leaf (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf))) .leaf)))) (.node true .leaf (.node false (.node false (.node true (.node false (.node true .leaf (.node true .leaf .leaf)) .leaf) (.node true (.node false .leaf (.node false .leaf .leaf)) (.node false .leaf .leaf))) (.node true .leaf (.node true .leaf (.node false (.node true (.node true .leaf .leaf) (.node true (.node false .leaf .leaf) .leaf)) .leaf)))) .leaf))) .leaf) (.node false (.node false .leaf (.node true (.node false (.node false .leaf (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf)) (.node false (.node true .leaf .leaf) .leaf)) .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p7 false (0,false) (1,true)) := by
  decide +kernel

private theorem p7h031 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node true .leaf .leaf) (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) (form p7 true (0,false) (1,true)) := by
  decide +kernel

private theorem p7h040 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) (form p7 false (0,false) (2,false)) := by
  decide +kernel

private theorem p7h041 :
    RaySign.check .leaf (form p7 true (0,false) (2,false)) := by
  decide +kernel

private theorem p7h050 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p7 false (0,false) (2,true)) := by
  decide +kernel

private theorem p7h051 :
    RaySign.check .leaf (form p7 true (0,false) (2,true)) := by
  decide +kernel

private theorem p7h060 :
    RaySign.check .leaf (form p7 false (0,false) (3,false)) := by
  decide +kernel

private theorem p7h061 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node true .leaf .leaf) (.node true (.node false .leaf .leaf) .leaf)) (.node true .leaf .leaf)) (.node false .leaf .leaf)) (.node true (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf)) (.node false (.node true (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf)) (.node true .leaf (.node true .leaf .leaf))) (.node false .leaf .leaf)) (form p7 true (0,false) (3,false)) := by
  decide +kernel

private theorem p7h070 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node true (.node false .leaf (.node false (.node true .leaf .leaf) .leaf)) (.node false .leaf (.node false (.node true (.node true .leaf .leaf) .leaf) (.node true (.node true (.node false (.node true .leaf (.node true .leaf .leaf)) (.node true .leaf .leaf)) (.node false .leaf (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf))) .leaf)))) (.node true .leaf (.node false (.node false (.node true (.node true .leaf .leaf) .leaf) (.node true .leaf .leaf)) .leaf))) .leaf) (.node false (.node false .leaf (.node true (.node false .leaf (.node false (.node true .leaf .leaf) (.node true .leaf .leaf))) .leaf)) (.node false (.node true (.node false (.node false (.node true .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf))) (.node true (.node false .leaf .leaf) .leaf)) (.node true .leaf (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)))) .leaf) (.node true .leaf .leaf)) (form p7 false (0,false) (3,true)) := by
  decide +kernel

private theorem p7h071 :
    RaySign.check (.node false (.node true (.node true (.node true (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p7 true (0,false) (3,true)) := by
  decide +kernel

private theorem p7h110 :
    RaySign.check .leaf (form p7 false (0,true) (0,true)) := by
  decide +kernel

private theorem p7h111 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false .leaf .leaf)) (.node true .leaf .leaf)) (.node false .leaf .leaf)) .leaf) .leaf) (form p7 true (0,true) (0,true)) := by
  decide +kernel

private theorem p7h120 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node false .leaf (.node false (.node true .leaf (.node true .leaf .leaf)) .leaf)) (.node true (.node false .leaf (.node false .leaf (.node true (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) (.node true .leaf .leaf)) .leaf))) .leaf)) (.node true .leaf (.node true (.node false .leaf .leaf) .leaf))) .leaf) (.node false (.node true .leaf .leaf) (.node true (.node false (.node true .leaf (.node false (.node true .leaf .leaf) (.node true .leaf .leaf))) .leaf) (.node false .leaf .leaf)))) .leaf) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) (.node false .leaf .leaf)) (.node false (.node true .leaf (.node false (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf)) (form p7 false (0,true) (1,false)) := by
  decide +kernel

private theorem p7h121 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p7 true (0,true) (1,false)) := by
  decide +kernel

private theorem p7h130 :
    RaySign.check .leaf (form p7 false (0,true) (1,true)) := by
  decide +kernel

private theorem p7h131 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) (.node false .leaf (.node false (.node false .leaf .leaf) .leaf))) .leaf) .leaf) .leaf) (.node true (.node true (.node true (.node true .leaf (.node false .leaf (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf))) .leaf) .leaf) .leaf)) (form p7 true (0,true) (1,true)) := by
  decide +kernel

private theorem p7h140 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (form p7 false (0,true) (2,false)) := by
  decide +kernel

private theorem p7h141 :
    RaySign.check (.node false (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)))))))) .leaf) (form p7 true (0,true) (2,false)) := by
  decide +kernel

private theorem p7h150 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf))) (.node true .leaf .leaf)) (.node false (.node false (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf)) .leaf) (form p7 false (0,true) (2,true)) := by
  decide +kernel

private theorem p7h151 :
    RaySign.check .leaf (form p7 true (0,true) (2,true)) := by
  decide +kernel

private theorem p7h160 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true .leaf (.node false .leaf (.node true .leaf .leaf))) .leaf)) (.node false .leaf (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)))) (.node true .leaf (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf))) .leaf) (.node false (.node false .leaf (.node true (.node false (.node false (.node true .leaf .leaf) (.node true (.node false (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p7 false (0,true) (3,false)) := by
  decide +kernel

private theorem p7h161 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (form p7 true (0,true) (3,false)) := by
  decide +kernel

private theorem p7h170 :
    RaySign.check .leaf (form p7 false (0,true) (3,true)) := by
  decide +kernel

private theorem p7h171 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) (.node false (.node true .leaf .leaf) .leaf)) .leaf) (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (form p7 true (0,true) (3,true)) := by
  decide +kernel

private theorem p7h220 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p7 false (1,false) (1,false)) := by
  decide +kernel

private theorem p7h221 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) (.node false .leaf (.node false (.node true (.node false (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) (form p7 true (1,false) (1,false)) := by
  decide +kernel

private theorem p7h230 :
    RaySign.check .leaf (form p7 false (1,false) (1,true)) := by
  decide +kernel

private theorem p7h231 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf) (.node false .leaf .leaf)) (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf)) .leaf) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) (.node false .leaf .leaf)) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf)) (form p7 true (1,false) (1,true)) := by
  decide +kernel

private theorem p7h240 :
    RaySign.check .leaf (form p7 false (1,false) (2,false)) := by
  decide +kernel

private theorem p7h241 :
    RaySign.check (.node true (.node false (.node false (.node false (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) (.node true (.node true .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf))) .leaf)) (.node false .leaf .leaf)) (form p7 true (1,false) (2,false)) := by
  decide +kernel

private theorem p7h250 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false .leaf (.node false (.node true .leaf .leaf) (.node true .leaf (.node true .leaf .leaf)))) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p7 false (1,false) (2,true)) := by
  decide +kernel

private theorem p7h251 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p7 true (1,false) (2,true)) := by
  decide +kernel

private theorem p7h260 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (.node false (.node false .leaf .leaf) .leaf)) .leaf) (form p7 false (1,false) (3,false)) := by
  decide +kernel

private theorem p7h261 :
    RaySign.check .leaf (form p7 true (1,false) (3,false)) := by
  decide +kernel

private theorem p7h270 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node false (.node true (.node true .leaf .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p7 false (1,false) (3,true)) := by
  decide +kernel

private theorem p7h271 :
    RaySign.check (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf) (form p7 true (1,false) (3,true)) := by
  decide +kernel

private theorem p7h330 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p7 false (1,true) (1,true)) := by
  decide +kernel

private theorem p7h331 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) (.node true (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p7 true (1,true) (1,true)) := by
  decide +kernel

private theorem p7h340 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node false (.node false (.node true (.node true .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf) (.node true (.node true .leaf (.node true .leaf .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node false .leaf (.node true (.node false (.node false .leaf (.node true (.node false (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) .leaf)) .leaf) .leaf))) (.node false (.node true .leaf (.node true .leaf (.node false (.node true .leaf (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf)) .leaf))) .leaf)) .leaf) (form p7 false (1,true) (2,false)) := by
  decide +kernel

private theorem p7h341 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p7 true (1,true) (2,false)) := by
  decide +kernel

private theorem p7h350 :
    RaySign.check (.node true (.node true .leaf .leaf) .leaf) (form p7 false (1,true) (2,true)) := by
  decide +kernel

private theorem p7h351 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node false .leaf (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)))) .leaf) (form p7 true (1,true) (2,true)) := by
  decide +kernel

private theorem p7h360 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node false .leaf .leaf) (.node true (.node true .leaf .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) .leaf) (.node true .leaf .leaf)) .leaf) (form p7 false (1,true) (3,false)) := by
  decide +kernel

private theorem p7h361 :
    RaySign.check .leaf (form p7 true (1,true) (3,false)) := by
  decide +kernel

private theorem p7h370 :
    RaySign.check (.node true (.node true (.node false (.node true (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) (form p7 false (1,true) (3,true)) := by
  decide +kernel

private theorem p7h371 :
    RaySign.check .leaf (form p7 true (1,true) (3,true)) := by
  decide +kernel

private theorem p7h440 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p7 false (2,false) (2,false)) := by
  decide +kernel

private theorem p7h441 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p7 true (2,false) (2,false)) := by
  decide +kernel

private theorem p7h450 :
    RaySign.check .leaf (form p7 false (2,false) (2,true)) := by
  decide +kernel

private theorem p7h451 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node true .leaf (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf)) (form p7 true (2,false) (2,true)) := by
  decide +kernel

private theorem p7h460 :
    RaySign.check (.node true (.node false .leaf .leaf) .leaf) (form p7 false (2,false) (3,false)) := by
  decide +kernel

private theorem p7h461 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf .leaf)))))))) .leaf) .leaf) (form p7 true (2,false) (3,false)) := by
  decide +kernel

private theorem p7h470 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node true .leaf (.node false .leaf (.node false (.node true .leaf .leaf) (.node true .leaf (.node true .leaf .leaf))))) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p7 false (2,false) (3,true)) := by
  decide +kernel

private theorem p7h471 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node true (.node false .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p7 true (2,false) (3,true)) := by
  decide +kernel

private theorem p7h550 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p7 false (2,true) (2,true)) := by
  decide +kernel

private theorem p7h551 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node false (.node true (.node true (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p7 true (2,true) (2,true)) := by
  decide +kernel

private theorem p7h560 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false .leaf (.node false (.node true (.node true .leaf (.node false (.node true .leaf .leaf) .leaf)) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf)) (form p7 false (2,true) (3,false)) := by
  decide +kernel

private theorem p7h561 :
    RaySign.check (.node false (.node true (.node true (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p7 true (2,true) (3,false)) := by
  decide +kernel

private theorem p7h570 :
    RaySign.check .leaf (form p7 false (2,true) (3,true)) := by
  decide +kernel

private theorem p7h571 :
    RaySign.check (.node true (.node true (.node true (.node false (.node true (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (.node false (.node false (.node false .leaf (.node true (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf)) .leaf) .leaf)) (form p7 true (2,true) (3,true)) := by
  decide +kernel

private theorem p7h660 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p7 false (3,false) (3,false)) := by
  decide +kernel

private theorem p7h661 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p7 true (3,false) (3,false)) := by
  decide +kernel

private theorem p7h670 :
    RaySign.check .leaf (form p7 false (3,false) (3,true)) := by
  decide +kernel

private theorem p7h671 :
    RaySign.check (.node false (.node false (.node false (.node false (.node true (.node true (.node true (.node false .leaf (.node false .leaf (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)))) .leaf) .leaf) .leaf) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf))) .leaf) .leaf) .leaf) (form p7 true (3,false) (3,true)) := by
  decide +kernel

private theorem p7h770 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p7 false (3,true) (3,true)) := by
  decide +kernel

private theorem p7h771 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) (.node false .leaf .leaf)) (.node true (.node false .leaf .leaf) (.node false (.node false .leaf .leaf) .leaf))) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) .leaf) (.node true .leaf .leaf)) (form p7 true (3,true) (3,true)) := by
  decide +kernel

theorem p7checked : Checked p7 :=
  checked_of_pass
    ⟨⟨_,p7h000⟩,⟨_,p7h001⟩⟩
    ⟨⟨_,p7h010⟩,⟨_,p7h011⟩⟩
    ⟨⟨_,p7h020⟩,⟨_,p7h021⟩⟩
    ⟨⟨_,p7h030⟩,⟨_,p7h031⟩⟩
    ⟨⟨_,p7h040⟩,⟨_,p7h041⟩⟩
    ⟨⟨_,p7h050⟩,⟨_,p7h051⟩⟩
    ⟨⟨_,p7h060⟩,⟨_,p7h061⟩⟩
    ⟨⟨_,p7h070⟩,⟨_,p7h071⟩⟩
    ⟨⟨_,p7h110⟩,⟨_,p7h111⟩⟩
    ⟨⟨_,p7h120⟩,⟨_,p7h121⟩⟩
    ⟨⟨_,p7h130⟩,⟨_,p7h131⟩⟩
    ⟨⟨_,p7h140⟩,⟨_,p7h141⟩⟩
    ⟨⟨_,p7h150⟩,⟨_,p7h151⟩⟩
    ⟨⟨_,p7h160⟩,⟨_,p7h161⟩⟩
    ⟨⟨_,p7h170⟩,⟨_,p7h171⟩⟩
    ⟨⟨_,p7h220⟩,⟨_,p7h221⟩⟩
    ⟨⟨_,p7h230⟩,⟨_,p7h231⟩⟩
    ⟨⟨_,p7h240⟩,⟨_,p7h241⟩⟩
    ⟨⟨_,p7h250⟩,⟨_,p7h251⟩⟩
    ⟨⟨_,p7h260⟩,⟨_,p7h261⟩⟩
    ⟨⟨_,p7h270⟩,⟨_,p7h271⟩⟩
    ⟨⟨_,p7h330⟩,⟨_,p7h331⟩⟩
    ⟨⟨_,p7h340⟩,⟨_,p7h341⟩⟩
    ⟨⟨_,p7h350⟩,⟨_,p7h351⟩⟩
    ⟨⟨_,p7h360⟩,⟨_,p7h361⟩⟩
    ⟨⟨_,p7h370⟩,⟨_,p7h371⟩⟩
    ⟨⟨_,p7h440⟩,⟨_,p7h441⟩⟩
    ⟨⟨_,p7h450⟩,⟨_,p7h451⟩⟩
    ⟨⟨_,p7h460⟩,⟨_,p7h461⟩⟩
    ⟨⟨_,p7h470⟩,⟨_,p7h471⟩⟩
    ⟨⟨_,p7h550⟩,⟨_,p7h551⟩⟩
    ⟨⟨_,p7h560⟩,⟨_,p7h561⟩⟩
    ⟨⟨_,p7h570⟩,⟨_,p7h571⟩⟩
    ⟨⟨_,p7h660⟩,⟨_,p7h661⟩⟩
    ⟨⟨_,p7h670⟩,⟨_,p7h671⟩⟩
    ⟨⟨_,p7h770⟩,⟨_,p7h771⟩⟩

end KuramotoCore.Round12.Rays.Cell22

#print axioms KuramotoCore.Round12.Rays.Cell22.p6checked
#print axioms KuramotoCore.Round12.Rays.Cell22.p7checked
