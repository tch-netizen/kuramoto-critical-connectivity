import RaysChecklist
import RayCell22Data

namespace KuramotoCore.Round12.Rays.Cell22

set_option maxRecDepth 35000
set_option maxHeartbeats 30000000
set_option Elab.async false

private theorem p4h000 :
    RaySign.check .leaf (form p4 false (0,false) (0,false)) := by
  decide +kernel

private theorem p4h001 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false .leaf .leaf)) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (form p4 true (0,false) (0,false)) := by
  decide +kernel

private theorem p4h010 :
    RaySign.check .leaf (form p4 false (0,false) (0,true)) := by
  decide +kernel

private theorem p4h011 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (.node false (.node false .leaf .leaf) .leaf)) .leaf) (.node false .leaf (.node true (.node true (.node true .leaf (.node true .leaf .leaf)) .leaf) .leaf))) .leaf) (.node false (.node false (.node false (.node true .leaf (.node false .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)))))) .leaf) .leaf) .leaf)) (form p4 true (0,false) (0,true)) := by
  decide +kernel

private theorem p4h020 :
    RaySign.check .leaf (form p4 false (0,false) (1,false)) := by
  decide +kernel

private theorem p4h021 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) (.node false .leaf (.node false .leaf .leaf))) (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (.node false .leaf .leaf)) .leaf) (form p4 true (0,false) (1,false)) := by
  decide +kernel

private theorem p4h030 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) (.node true .leaf (.node true (.node false .leaf .leaf) .leaf))) (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf)) (.node false .leaf (.node false (.node true .leaf .leaf) (.node true (.node false .leaf .leaf) (.node true .leaf .leaf))))) (.node false (.node true .leaf (.node false (.node true .leaf (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false .leaf .leaf))) .leaf)) .leaf)) .leaf) (.node false (.node false .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p4 false (0,false) (1,true)) := by
  decide +kernel

private theorem p4h031 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false .leaf .leaf) (.node true (.node false .leaf .leaf) .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) (form p4 true (0,false) (1,true)) := by
  decide +kernel

private theorem p4h040 :
    RaySign.check (.node false (.node true (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf)) (.node false (.node false (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)) (.node true (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (form p4 false (0,false) (2,false)) := by
  decide +kernel

private theorem p4h041 :
    RaySign.check .leaf (form p4 true (0,false) (2,false)) := by
  decide +kernel

private theorem p4h050 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p4 false (0,false) (2,true)) := by
  decide +kernel

private theorem p4h051 :
    RaySign.check (.node false (.node false .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false (.node false .leaf .leaf) .leaf))))))))) .leaf) (form p4 true (0,false) (2,true)) := by
  decide +kernel

private theorem p4h060 :
    RaySign.check .leaf (form p4 false (0,false) (3,false)) := by
  decide +kernel

private theorem p4h061 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) (.node true (.node true .leaf .leaf) .leaf)) (.node false .leaf .leaf)) (.node false .leaf (.node true .leaf .leaf))) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) (form p4 true (0,false) (3,false)) := by
  decide +kernel

private theorem p4h070 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node true .leaf .leaf) .leaf) (.node true (.node true .leaf (.node false .leaf .leaf)) (.node true .leaf .leaf))) (.node false (.node true .leaf (.node true .leaf .leaf)) (.node true .leaf (.node true .leaf .leaf)))) (.node false .leaf (.node false .leaf (.node true .leaf .leaf)))) (.node true .leaf (.node false (.node false (.node true (.node true .leaf .leaf) .leaf) (.node true (.node true .leaf .leaf) (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf))) (.node false (.node true .leaf (.node true (.node false (.node true .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf) (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) (.node true .leaf .leaf)))) .leaf)))) .leaf) (.node false (.node false .leaf (.node true (.node false .leaf (.node false .leaf .leaf)) .leaf)) (.node true .leaf .leaf))) .leaf) (.node true .leaf (.node true .leaf (.node false (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf)))) .leaf) .leaf) (form p4 false (0,false) (3,true)) := by
  decide +kernel

private theorem p4h071 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p4 true (0,false) (3,true)) := by
  decide +kernel

private theorem p4h110 :
    RaySign.check .leaf (form p4 false (0,true) (0,true)) := by
  decide +kernel

private theorem p4h111 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (form p4 true (0,true) (0,true)) := by
  decide +kernel

private theorem p4h120 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) (.node false .leaf (.node true (.node false .leaf .leaf) (.node false .leaf (.node true (.node false .leaf .leaf) (.node false .leaf (.node false .leaf (.node true .leaf .leaf)))))))) (.node true .leaf (.node true .leaf (.node false (.node false (.node true .leaf (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf)) .leaf) .leaf)))) (.node false .leaf (.node false (.node true (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false .leaf .leaf)) .leaf) (.node true .leaf .leaf)) .leaf) (.node true .leaf .leaf)))) .leaf) (.node true .leaf (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true .leaf .leaf) .leaf)))) .leaf) (.node false (.node false .leaf (.node true (.node false .leaf (.node false .leaf (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf))) .leaf)) (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node true .leaf (.node true .leaf .leaf)) .leaf) (.node false .leaf .leaf)) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf))) .leaf) (.node true .leaf (.node true .leaf (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf)))) .leaf) (.node true (.node true (.node false .leaf (.node true (.node true (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node true .leaf (.node true .leaf .leaf)))))))) .leaf) .leaf)) .leaf) .leaf)) (form p4 false (0,true) (1,false)) := by
  decide +kernel

private theorem p4h121 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p4 true (0,true) (1,false)) := by
  decide +kernel

private theorem p4h130 :
    RaySign.check .leaf (form p4 false (0,true) (1,true)) := by
  decide +kernel

private theorem p4h131 :
    RaySign.check (.node true (.node false (.node false (.node false (.node true (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node true (.node true .leaf (.node true (.node true .leaf .leaf) .leaf)) .leaf)) .leaf) (form p4 true (0,true) (1,true)) := by
  decide +kernel

private theorem p4h140 :
    RaySign.check (.node true (.node true (.node true (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (form p4 false (0,true) (2,false)) := by
  decide +kernel

private theorem p4h141 :
    RaySign.check (.node false (.node false .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)))))))) (.node true (.node false .leaf (.node false .leaf (.node true .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf))))))) .leaf)) (form p4 true (0,true) (2,false)) := by
  decide +kernel

private theorem p4h150 :
    RaySign.check (.node false (.node false (.node false (.node false (.node true (.node true (.node true .leaf .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) (.node true (.node true .leaf .leaf) .leaf)) (form p4 false (0,true) (2,true)) := by
  decide +kernel

private theorem p4h151 :
    RaySign.check .leaf (form p4 true (0,true) (2,true)) := by
  decide +kernel

private theorem p4h160 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node false (.node true (.node false (.node true (.node false (.node true .leaf .leaf) (.node true .leaf (.node false (.node true .leaf .leaf) (.node true .leaf (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)))))) .leaf) (.node true (.node true .leaf .leaf) (.node false (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf))) .leaf) (.node true .leaf (.node false .leaf .leaf))) .leaf) .leaf) (.node false (.node false (.node false .leaf (.node true (.node false .leaf (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf)) .leaf)) (.node true (.node false (.node false (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p4 false (0,true) (3,false)) := by
  decide +kernel

private theorem p4h161 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) (.node true .leaf (.node false .leaf (.node false .leaf .leaf)))) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node true .leaf .leaf)) (.node true (.node true .leaf (.node true .leaf .leaf)) .leaf)) (.node false (.node false (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) (.node false (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (form p4 true (0,true) (3,false)) := by
  decide +kernel

private theorem p4h170 :
    RaySign.check .leaf (form p4 false (0,true) (3,true)) := by
  decide +kernel

private theorem p4h171 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) (form p4 true (0,true) (3,true)) := by
  decide +kernel

private theorem p4h220 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p4 false (1,false) (1,false)) := by
  decide +kernel

private theorem p4h221 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) (.node true .leaf (.node false .leaf (.node false .leaf (.node true .leaf .leaf))))) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (form p4 true (1,false) (1,false)) := by
  decide +kernel

private theorem p4h230 :
    RaySign.check .leaf (form p4 false (1,false) (1,true)) := by
  decide +kernel

private theorem p4h231 :
    RaySign.check (.node true (.node true (.node true (.node false (.node true (.node false (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf .leaf))))) (.node false (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (.node false (.node true (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) (.node false (.node false (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf)) .leaf)) (.node false (.node false (.node true (.node false (.node false (.node false .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) (.node false .leaf .leaf)) .leaf) .leaf)) (.node false (.node false (.node false (.node true .leaf (.node false .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)))))) .leaf) .leaf) .leaf)) (form p4 true (1,false) (1,true)) := by
  decide +kernel

private theorem p4h240 :
    RaySign.check .leaf (form p4 false (1,false) (2,false)) := by
  decide +kernel

private theorem p4h241 :
    RaySign.check (.node true (.node false (.node false (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf)) (.node true (.node true (.node false (.node true (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) (.node true (.node true .leaf (.node true (.node false (.node false (.node true .leaf .leaf) (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf)) .leaf)) .leaf) (form p4 true (1,false) (2,false)) := by
  decide +kernel

private theorem p4h250 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node true (.node false (.node true (.node false .leaf .leaf) (.node false .leaf (.node true (.node false .leaf .leaf) (.node false .leaf (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)))))) (.node true .leaf (.node false (.node false (.node true .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf) .leaf))) (.node false .leaf (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) (.node false .leaf (.node true .leaf .leaf))))) (.node true .leaf (.node false (.node true .leaf (.node false (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf)) .leaf))) (.node false .leaf (.node false (.node true (.node false (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) (form p4 false (1,false) (2,true)) := by
  decide +kernel

private theorem p4h251 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf) (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (form p4 true (1,false) (2,true)) := by
  decide +kernel

private theorem p4h260 :
    RaySign.check (.node false (.node false (.node false (.node false (.node true (.node false (.node true (.node true (.node true .leaf (.node false .leaf .leaf)) (.node false .leaf .leaf)) (.node false .leaf .leaf)) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) (form p4 false (1,false) (3,false)) := by
  decide +kernel

private theorem p4h261 :
    RaySign.check .leaf (form p4 true (1,false) (3,false)) := by
  decide +kernel

private theorem p4h270 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) (.node true .leaf (.node false .leaf .leaf))) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p4 false (1,false) (3,true)) := by
  decide +kernel

private theorem p4h271 :
    RaySign.check (.node true (.node true .leaf .leaf) (.node false (.node false .leaf .leaf) .leaf)) (form p4 true (1,false) (3,true)) := by
  decide +kernel

private theorem p4h330 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p4 false (1,true) (1,true)) := by
  decide +kernel

private theorem p4h331 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p4 true (1,true) (1,true)) := by
  decide +kernel

private theorem p4h340 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node false (.node false (.node true .leaf (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf)) (.node true .leaf (.node true (.node false (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) (.node false .leaf (.node true (.node false (.node true (.node false .leaf (.node true .leaf (.node true (.node false .leaf .leaf) .leaf))) .leaf) .leaf) .leaf))) .leaf) (.node false .leaf (.node true (.node true (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node true .leaf (.node true .leaf .leaf))))))) .leaf) .leaf))) .leaf) (.node false (.node true .leaf (.node true .leaf (.node true .leaf (.node false (.node false (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)))) .leaf)) (form p4 false (1,true) (2,false)) := by
  decide +kernel

private theorem p4h341 :
    RaySign.check (.node true (.node false (.node false (.node false (.node true (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p4 true (1,true) (2,false)) := by
  decide +kernel

private theorem p4h350 :
    RaySign.check .leaf (form p4 false (1,true) (2,true)) := by
  decide +kernel

private theorem p4h351 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node true (.node true .leaf (.node true (.node true .leaf .leaf) .leaf)) .leaf)) .leaf) (form p4 true (1,true) (2,true)) := by
  decide +kernel

private theorem p4h360 :
    RaySign.check (.node true (.node false (.node false (.node false (.node true (.node false (.node false (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) (.node true .leaf .leaf)) (.node true (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf)) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node true (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) (.node true .leaf .leaf)) (.node false (.node false (.node false (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf)) (form p4 false (1,true) (3,false)) := by
  decide +kernel

private theorem p4h361 :
    RaySign.check (.node true .leaf (.node true .leaf (.node false (.node false (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf .leaf))))))) .leaf) .leaf))) (form p4 true (1,true) (3,false)) := by
  decide +kernel

private theorem p4h370 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) (.node true (.node true .leaf .leaf) .leaf)) (.node false .leaf .leaf)) .leaf) (.node true (.node true .leaf .leaf) .leaf)) .leaf) .leaf) (form p4 false (1,true) (3,true)) := by
  decide +kernel

private theorem p4h371 :
    RaySign.check .leaf (form p4 true (1,true) (3,true)) := by
  decide +kernel

private theorem p4h440 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node true (.node true (.node true (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p4 false (2,false) (2,false)) := by
  decide +kernel

private theorem p4h441 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) (.node false .leaf (.node false .leaf (.node true .leaf (.node false .leaf (.node false (.node true .leaf (.node true .leaf .leaf)) .leaf)))))) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) (form p4 true (2,false) (2,false)) := by
  decide +kernel

private theorem p4h450 :
    RaySign.check .leaf (form p4 false (2,false) (2,true)) := by
  decide +kernel

private theorem p4h451 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false .leaf (.node true (.node false (.node true (.node false .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf) .leaf) .leaf)) (.node false (.node false (.node true (.node false (.node false (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) (.node true (.node true .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf))))))) .leaf)) .leaf) (.node false (.node false (.node false (.node true (.node false (.node true .leaf (.node false .leaf (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) .leaf)) (form p4 true (2,false) (2,true)) := by
  decide +kernel

private theorem p4h460 :
    RaySign.check (.node true .leaf .leaf) (form p4 false (2,false) (3,false)) := by
  decide +kernel

private theorem p4h461 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf)) .leaf) .leaf) (.node false (.node false (.node true (.node false .leaf (.node true .leaf (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf))) .leaf) .leaf) .leaf)) .leaf) (form p4 true (2,false) (3,false)) := by
  decide +kernel

private theorem p4h470 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node true .leaf (.node false (.node true .leaf (.node false .leaf (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf))) (.node true .leaf (.node false (.node true .leaf .leaf) .leaf)))) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p4 false (2,false) (3,true)) := by
  decide +kernel

private theorem p4h471 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p4 true (2,false) (3,true)) := by
  decide +kernel

private theorem p4h550 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p4 false (2,true) (2,true)) := by
  decide +kernel

private theorem p4h551 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node true .leaf (.node false .leaf .leaf)) (.node false (.node false .leaf (.node true .leaf .leaf)) .leaf)) (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p4 true (2,true) (2,true)) := by
  decide +kernel

private theorem p4h560 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false .leaf (.node false .leaf .leaf)) (.node false .leaf (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node true .leaf .leaf) (.node true (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf))) .leaf) (.node false (.node true (.node false .leaf (.node false .leaf .leaf)) (.node false .leaf (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf))) .leaf)) .leaf) (.node true (.node true (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf)) (form p4 false (2,true) (3,false)) := by
  decide +kernel

private theorem p4h561 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p4 true (2,true) (3,false)) := by
  decide +kernel

private theorem p4h570 :
    RaySign.check .leaf (form p4 false (2,true) (3,true)) := by
  decide +kernel

private theorem p4h571 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node true .leaf .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) (.node false (.node true (.node false .leaf (.node false .leaf .leaf)) .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (.node true (.node true (.node true (.node true .leaf (.node false (.node false .leaf (.node true .leaf (.node false .leaf (.node false .leaf .leaf)))) .leaf)) (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf)) (form p4 true (2,true) (3,true)) := by
  decide +kernel

private theorem p4h660 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p4 false (3,false) (3,false)) := by
  decide +kernel

private theorem p4h661 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false .leaf (.node true .leaf (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)))) (.node false (.node false .leaf (.node false (.node true .leaf .leaf) (.node true .leaf .leaf))) .leaf)) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (form p4 true (3,false) (3,false)) := by
  decide +kernel

private theorem p4h670 :
    RaySign.check .leaf (form p4 false (3,false) (3,true)) := by
  decide +kernel

private theorem p4h671 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf) (.node true .leaf .leaf))) .leaf) (.node true .leaf .leaf)) .leaf) (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf)) (.node true (.node true (.node true .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf) .leaf)) (.node true (.node true (.node true .leaf (.node true .leaf .leaf)) (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf))))))) .leaf)) (.node false (.node false (.node true (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf) (.node false (.node false .leaf (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf)) .leaf)) .leaf) .leaf)) (.node false (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (form p4 true (3,false) (3,true)) := by
  decide +kernel

private theorem p4h770 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p4 false (3,true) (3,true)) := by
  decide +kernel

private theorem p4h771 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) (.node true .leaf (.node false .leaf (.node false .leaf (.node true .leaf .leaf))))) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (form p4 true (3,true) (3,true)) := by
  decide +kernel

theorem p4checked : Checked p4 :=
  checked_of_pass
    ⟨⟨_,p4h000⟩,⟨_,p4h001⟩⟩
    ⟨⟨_,p4h010⟩,⟨_,p4h011⟩⟩
    ⟨⟨_,p4h020⟩,⟨_,p4h021⟩⟩
    ⟨⟨_,p4h030⟩,⟨_,p4h031⟩⟩
    ⟨⟨_,p4h040⟩,⟨_,p4h041⟩⟩
    ⟨⟨_,p4h050⟩,⟨_,p4h051⟩⟩
    ⟨⟨_,p4h060⟩,⟨_,p4h061⟩⟩
    ⟨⟨_,p4h070⟩,⟨_,p4h071⟩⟩
    ⟨⟨_,p4h110⟩,⟨_,p4h111⟩⟩
    ⟨⟨_,p4h120⟩,⟨_,p4h121⟩⟩
    ⟨⟨_,p4h130⟩,⟨_,p4h131⟩⟩
    ⟨⟨_,p4h140⟩,⟨_,p4h141⟩⟩
    ⟨⟨_,p4h150⟩,⟨_,p4h151⟩⟩
    ⟨⟨_,p4h160⟩,⟨_,p4h161⟩⟩
    ⟨⟨_,p4h170⟩,⟨_,p4h171⟩⟩
    ⟨⟨_,p4h220⟩,⟨_,p4h221⟩⟩
    ⟨⟨_,p4h230⟩,⟨_,p4h231⟩⟩
    ⟨⟨_,p4h240⟩,⟨_,p4h241⟩⟩
    ⟨⟨_,p4h250⟩,⟨_,p4h251⟩⟩
    ⟨⟨_,p4h260⟩,⟨_,p4h261⟩⟩
    ⟨⟨_,p4h270⟩,⟨_,p4h271⟩⟩
    ⟨⟨_,p4h330⟩,⟨_,p4h331⟩⟩
    ⟨⟨_,p4h340⟩,⟨_,p4h341⟩⟩
    ⟨⟨_,p4h350⟩,⟨_,p4h351⟩⟩
    ⟨⟨_,p4h360⟩,⟨_,p4h361⟩⟩
    ⟨⟨_,p4h370⟩,⟨_,p4h371⟩⟩
    ⟨⟨_,p4h440⟩,⟨_,p4h441⟩⟩
    ⟨⟨_,p4h450⟩,⟨_,p4h451⟩⟩
    ⟨⟨_,p4h460⟩,⟨_,p4h461⟩⟩
    ⟨⟨_,p4h470⟩,⟨_,p4h471⟩⟩
    ⟨⟨_,p4h550⟩,⟨_,p4h551⟩⟩
    ⟨⟨_,p4h560⟩,⟨_,p4h561⟩⟩
    ⟨⟨_,p4h570⟩,⟨_,p4h571⟩⟩
    ⟨⟨_,p4h660⟩,⟨_,p4h661⟩⟩
    ⟨⟨_,p4h670⟩,⟨_,p4h671⟩⟩
    ⟨⟨_,p4h770⟩,⟨_,p4h771⟩⟩

private theorem p5h000 :
    RaySign.check .leaf (form p5 false (0,false) (0,false)) := by
  decide +kernel

private theorem p5h001 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) (.node true .leaf .leaf)) (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p5 true (0,false) (0,false)) := by
  decide +kernel

private theorem p5h010 :
    RaySign.check .leaf (form p5 false (0,false) (0,true)) := by
  decide +kernel

private theorem p5h011 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node false (.node false .leaf .leaf) (.node true .leaf .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) (.node false (.node false (.node true .leaf (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf (.node false .leaf .leaf)))))) .leaf) .leaf)) (.node true (.node true (.node true (.node true .leaf (.node true .leaf (.node true .leaf .leaf))) .leaf) .leaf) .leaf)) (form p5 true (0,false) (0,true)) := by
  decide +kernel

private theorem p5h020 :
    RaySign.check .leaf (form p5 false (0,false) (1,false)) := by
  decide +kernel

private theorem p5h021 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf))) .leaf) .leaf) (form p5 true (0,false) (1,false)) := by
  decide +kernel

private theorem p5h030 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) (.node true (.node true .leaf (.node false .leaf .leaf)) (.node true (.node false .leaf (.node true (.node true (.node false .leaf .leaf) (.node false .leaf (.node false .leaf .leaf))) (.node true (.node false .leaf .leaf) .leaf))) .leaf))) (.node false (.node true .leaf (.node true (.node false (.node true .leaf (.node true .leaf .leaf)) .leaf) (.node false .leaf .leaf))) .leaf)) (.node false .leaf (.node false .leaf (.node true .leaf .leaf)))) (.node true .leaf (.node false (.node false (.node true .leaf (.node true .leaf .leaf)) (.node true .leaf (.node true .leaf (.node false .leaf .leaf)))) .leaf))) .leaf) (.node false (.node false .leaf (.node true (.node false (.node false .leaf (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p5 false (0,false) (1,true)) := by
  decide +kernel

private theorem p5h031 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false .leaf .leaf))) .leaf) .leaf) .leaf) (form p5 true (0,false) (1,true)) := by
  decide +kernel

private theorem p5h040 :
    RaySign.check (.node false (.node false (.node false (.node false (.node true (.node false (.node true .leaf (.node false .leaf .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf)) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) (form p5 false (0,false) (2,false)) := by
  decide +kernel

private theorem p5h041 :
    RaySign.check (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false (.node false (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf)))))) (form p5 true (0,false) (2,false)) := by
  decide +kernel

private theorem p5h050 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 false (0,false) (2,true)) := by
  decide +kernel

private theorem p5h051 :
    RaySign.check .leaf (form p5 true (0,false) (2,true)) := by
  decide +kernel

private theorem p5h060 :
    RaySign.check .leaf (form p5 false (0,false) (3,false)) := by
  decide +kernel

private theorem p5h061 :
    RaySign.check (.node true (.node false (.node false (.node false (.node true (.node true (.node false (.node false (.node true .leaf .leaf) .leaf) (.node true (.node true .leaf .leaf) .leaf)) (.node false .leaf .leaf)) (.node false (.node true .leaf .leaf) (.node true .leaf .leaf))) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf)) (.node true (.node true (.node true (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf)) (.node true (.node true .leaf .leaf) (.node false .leaf (.node true .leaf (.node true .leaf .leaf))))) .leaf) (form p5 true (0,false) (3,false)) := by
  decide +kernel

private theorem p5h070 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) (.node false (.node true .leaf (.node true (.node false .leaf .leaf) (.node false .leaf (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf)))) (.node true .leaf (.node true .leaf (.node false (.node true .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf))) .leaf))))) (.node false .leaf (.node false .leaf (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf)))) (.node true .leaf (.node false (.node false (.node true (.node true .leaf .leaf) .leaf) (.node true .leaf .leaf)) (.node false (.node true .leaf .leaf) .leaf)))) .leaf) (.node false (.node false .leaf (.node true (.node false .leaf (.node false (.node true (.node true .leaf .leaf) .leaf) (.node true (.node true .leaf (.node false .leaf (.node true .leaf .leaf))) .leaf))) .leaf)) (.node false (.node false (.node true (.node false (.node true .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf))) (.node true (.node false .leaf .leaf) .leaf)) (.node false (.node true .leaf (.node false .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)))))) .leaf)) .leaf) (.node true (.node false .leaf (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) .leaf)) (form p5 false (0,false) (3,true)) := by
  decide +kernel

private theorem p5h071 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 true (0,false) (3,true)) := by
  decide +kernel

private theorem p5h110 :
    RaySign.check .leaf (form p5 false (0,true) (0,true)) := by
  decide +kernel

private theorem p5h111 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (form p5 true (0,true) (0,true)) := by
  decide +kernel

private theorem p5h120 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true .leaf .leaf) (.node true (.node true .leaf (.node false .leaf (.node false .leaf .leaf))) (.node false .leaf (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf)))) (.node false (.node true .leaf (.node true (.node false (.node true (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf)) (.node true .leaf (.node true .leaf .leaf)))) (.node false .leaf .leaf)) (.node true .leaf (.node false .leaf .leaf))) .leaf) (.node false (.node false .leaf (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf)) (.node false (.node true (.node false (.node false (.node true .leaf (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf)) (.node true .leaf (.node true .leaf .leaf))) .leaf) (.node false .leaf .leaf)) .leaf))) .leaf) (.node false (.node true .leaf (.node false (.node true .leaf (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf .leaf))))) .leaf)) .leaf)) .leaf) (.node true (.node false .leaf (.node true (.node true (.node false .leaf (.node false .leaf (.node false .leaf (.node true (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)) .leaf)))) .leaf) .leaf)) .leaf)) (form p5 false (0,true) (1,false)) := by
  decide +kernel

private theorem p5h121 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 true (0,true) (1,false)) := by
  decide +kernel

private theorem p5h130 :
    RaySign.check .leaf (form p5 false (0,true) (1,true)) := by
  decide +kernel

private theorem p5h131 :
    RaySign.check (.node true (.node false (.node true (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) (.node false .leaf .leaf)) (.node false .leaf .leaf))) (.node false (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) .leaf) (form p5 true (0,true) (1,true)) := by
  decide +kernel

private theorem p5h140 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 false (0,true) (2,false)) := by
  decide +kernel

private theorem p5h141 :
    RaySign.check (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false (.node true .leaf (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf))) .leaf)))))) (form p5 true (0,true) (2,false)) := by
  decide +kernel

private theorem p5h150 :
    RaySign.check (.node false (.node false (.node false (.node false (.node true (.node false (.node true (.node true .leaf .leaf) .leaf) (.node true (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.node true .leaf .leaf)) .leaf) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf)) (form p5 false (0,true) (2,true)) := by
  decide +kernel

private theorem p5h151 :
    RaySign.check .leaf (form p5 true (0,true) (2,true)) := by
  decide +kernel

private theorem p5h160 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true .leaf .leaf) (.node true .leaf (.node true (.node false .leaf (.node true (.node true .leaf (.node false .leaf .leaf)) (.node true (.node false .leaf (.node false .leaf .leaf)) (.node false .leaf (.node false .leaf .leaf))))) .leaf))) (.node false (.node true .leaf (.node true .leaf (.node false (.node false .leaf .leaf) .leaf))) .leaf)) (.node false .leaf (.node false .leaf .leaf))) (.node true .leaf (.node false .leaf .leaf))) .leaf) (.node false (.node false .leaf (.node true (.node false (.node false .leaf (.node true (.node true (.node false .leaf .leaf) (.node false .leaf (.node true .leaf .leaf))) .leaf)) (.node false (.node true .leaf .leaf) .leaf)) .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p5 false (0,true) (3,false)) := by
  decide +kernel

private theorem p5h161 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 true (0,true) (3,false)) := by
  decide +kernel

private theorem p5h170 :
    RaySign.check .leaf (form p5 false (0,true) (3,true)) := by
  decide +kernel

private theorem p5h171 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node true (.node false .leaf (.node false .leaf (.node true .leaf .leaf))) .leaf) .leaf) .leaf) (.node true .leaf (.node true (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf))) .leaf) .leaf) (form p5 true (0,true) (3,true)) := by
  decide +kernel

private theorem p5h220 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 false (1,false) (1,false)) := by
  decide +kernel

private theorem p5h221 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node false .leaf (.node false (.node true .leaf .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) (form p5 true (1,false) (1,false)) := by
  decide +kernel

private theorem p5h230 :
    RaySign.check .leaf (form p5 false (1,false) (1,true)) := by
  decide +kernel

private theorem p5h231 :
    RaySign.check (.node true (.node false (.node true (.node true (.node true (.node false .leaf (.node false .leaf .leaf)) (.node false (.node false (.node false (.node false .leaf (.node false (.node true .leaf .leaf) .leaf)) .leaf) .leaf) (.node false (.node false .leaf (.node true .leaf .leaf)) .leaf))) (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf)) (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false (.node false (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf)) .leaf)) (.node true .leaf .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (form p5 true (1,false) (1,true)) := by
  decide +kernel

private theorem p5h240 :
    RaySign.check .leaf (form p5 false (1,false) (2,false)) := by
  decide +kernel

private theorem p5h241 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node false (.node true .leaf .leaf) (.node true (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 true (1,false) (2,false)) := by
  decide +kernel

private theorem p5h250 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false .leaf (.node false (.node true .leaf .leaf) (.node true .leaf (.node true (.node false .leaf .leaf) .leaf)))) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 false (1,false) (2,true)) := by
  decide +kernel

private theorem p5h251 :
    RaySign.check (.node true (.node true (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p5 true (1,false) (2,true)) := by
  decide +kernel

private theorem p5h260 :
    RaySign.check (.node false (.node false (.node false (.node false (.node true (.node false (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) (.node false (.node true (.node true .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf)) (form p5 false (1,false) (3,false)) := by
  decide +kernel

private theorem p5h261 :
    RaySign.check .leaf (form p5 true (1,false) (3,false)) := by
  decide +kernel

private theorem p5h270 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) (.node true .leaf (.node false .leaf .leaf))) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 false (1,false) (3,true)) := by
  decide +kernel

private theorem p5h271 :
    RaySign.check (.node true .leaf (.node true .leaf (.node false (.node true .leaf (.node true .leaf (.node false .leaf (.node false (.node false .leaf .leaf) .leaf)))) .leaf))) (form p5 true (1,false) (3,true)) := by
  decide +kernel

private theorem p5h330 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 false (1,true) (1,true)) := by
  decide +kernel

private theorem p5h331 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) (.node false .leaf .leaf)) (.node true (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 true (1,true) (1,true)) := by
  decide +kernel

private theorem p5h340 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node true (.node false (.node false .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true (.node false .leaf (.node false .leaf .leaf)) (.node false .leaf .leaf)))))) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf))) (.node false .leaf (.node true (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf))) (.node true .leaf (.node false (.node true .leaf (.node false (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf) .leaf)) .leaf))) .leaf) (form p5 false (1,true) (2,false)) := by
  decide +kernel

private theorem p5h341 :
    RaySign.check (.node false (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) (form p5 true (1,true) (2,false)) := by
  decide +kernel

private theorem p5h350 :
    RaySign.check (.node true .leaf .leaf) (form p5 false (1,true) (2,true)) := by
  decide +kernel

private theorem p5h351 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) (.node false (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf) (.node false .leaf (.node true (.node true (.node true .leaf (.node true .leaf .leaf)) .leaf) .leaf))) (form p5 true (1,true) (2,true)) := by
  decide +kernel

private theorem p5h360 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node true (.node true (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node false (.node false .leaf .leaf) .leaf)) .leaf) (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf))) (.node true (.node true (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) (.node true (.node true (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) (form p5 false (1,true) (3,false)) := by
  decide +kernel

private theorem p5h361 :
    RaySign.check .leaf (form p5 true (1,true) (3,false)) := by
  decide +kernel

private theorem p5h370 :
    RaySign.check (.node true (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) (.node true .leaf .leaf)) (.node false .leaf .leaf)) (.node true (.node false .leaf .leaf) (.node false .leaf .leaf))) (.node true (.node true .leaf .leaf) .leaf)) (.node false .leaf .leaf)) .leaf) (form p5 false (1,true) (3,true)) := by
  decide +kernel

private theorem p5h371 :
    RaySign.check .leaf (form p5 true (1,true) (3,true)) := by
  decide +kernel

private theorem p5h440 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 false (2,false) (2,false)) := by
  decide +kernel

private theorem p5h441 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 true (2,false) (2,false)) := by
  decide +kernel

private theorem p5h450 :
    RaySign.check .leaf (form p5 false (2,false) (2,true)) := by
  decide +kernel

private theorem p5h451 :
    RaySign.check (.node false (.node true (.node true (.node true (.node true (.node false (.node false (.node true .leaf .leaf) (.node true .leaf (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf))) .leaf) (.node false (.node false (.node true (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) (.node false (.node false (.node true (.node false (.node false .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf))) .leaf) .leaf) .leaf) .leaf)) .leaf) (form p5 true (2,false) (2,true)) := by
  decide +kernel

private theorem p5h460 :
    RaySign.check (.node true (.node false .leaf .leaf) .leaf) (form p5 false (2,false) (3,false)) := by
  decide +kernel

private theorem p5h461 :
    RaySign.check (.node true (.node false (.node true (.node true (.node true (.node false (.node true (.node false (.node false (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf) (.node true (.node false .leaf .leaf) .leaf)) (.node false (.node false (.node false (.node false (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf)) (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) (.node false (.node false (.node false .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false (.node false .leaf .leaf) .leaf))))))) .leaf) .leaf)) (form p5 true (2,false) (3,false)) := by
  decide +kernel

private theorem p5h470 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false (.node false .leaf (.node true (.node false .leaf (.node false .leaf .leaf)) .leaf)) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p5 false (2,false) (3,true)) := by
  decide +kernel

private theorem p5h471 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node true (.node true .leaf .leaf) (.node false .leaf (.node true (.node false .leaf .leaf) .leaf))) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 true (2,false) (3,true)) := by
  decide +kernel

private theorem p5h550 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 false (2,true) (2,true)) := by
  decide +kernel

private theorem p5h551 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node true (.node true (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 true (2,true) (2,true)) := by
  decide +kernel

private theorem p5h560 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false .leaf (.node false (.node true (.node true .leaf (.node false (.node true .leaf (.node true .leaf (.node true .leaf .leaf))) (.node true .leaf (.node true .leaf (.node true .leaf .leaf))))) (.node false .leaf .leaf)) .leaf)) .leaf) .leaf) (.node true .leaf (.node true (.node false (.node false .leaf (.node false .leaf (.node false (.node false .leaf (.node true .leaf .leaf)) .leaf))) .leaf) (.node false (.node false .leaf (.node false .leaf (.node false .leaf .leaf))) .leaf)))) .leaf) (.node true (.node false .leaf (.node true (.node true (.node true (.node true .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf)) .leaf)) (form p5 false (2,true) (3,false)) := by
  decide +kernel

private theorem p5h561 :
    RaySign.check (.node false (.node false .leaf .leaf) .leaf) (form p5 true (2,true) (3,false)) := by
  decide +kernel

private theorem p5h570 :
    RaySign.check .leaf (form p5 false (2,true) (3,true)) := by
  decide +kernel

private theorem p5h571 :
    RaySign.check (.node false (.node true (.node true (.node true (.node true (.node false (.node false (.node false (.node false .leaf .leaf) (.node true .leaf .leaf)) .leaf) (.node true (.node false .leaf .leaf) .leaf)) (.node false .leaf .leaf)) .leaf) .leaf) (.node false (.node false .leaf (.node true .leaf (.node false .leaf (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf)))) .leaf)) (.node true .leaf .leaf)) (form p5 true (2,true) (3,true)) := by
  decide +kernel

private theorem p5h660 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 false (3,false) (3,false)) := by
  decide +kernel

private theorem p5h661 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node true .leaf (.node false .leaf (.node true .leaf (.node false .leaf .leaf)))) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 true (3,false) (3,false)) := by
  decide +kernel

private theorem p5h670 :
    RaySign.check .leaf (form p5 false (3,false) (3,true)) := by
  decide +kernel

private theorem p5h671 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node true (.node true (.node false .leaf (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) (.node true .leaf .leaf)) .leaf)) .leaf) .leaf) (.node false .leaf (.node false .leaf (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf)))) .leaf) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf)) (.node true (.node true (.node true (.node true (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf (.node true .leaf .leaf))))) .leaf) .leaf) .leaf) .leaf)) (.node true (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (form p5 true (3,false) (3,true)) := by
  decide +kernel

private theorem p5h770 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p5 false (3,true) (3,true)) := by
  decide +kernel

private theorem p5h771 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false .leaf (.node false (.node true (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true .leaf .leaf) .leaf)) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) (form p5 true (3,true) (3,true)) := by
  decide +kernel

theorem p5checked : Checked p5 :=
  checked_of_pass
    ⟨⟨_,p5h000⟩,⟨_,p5h001⟩⟩
    ⟨⟨_,p5h010⟩,⟨_,p5h011⟩⟩
    ⟨⟨_,p5h020⟩,⟨_,p5h021⟩⟩
    ⟨⟨_,p5h030⟩,⟨_,p5h031⟩⟩
    ⟨⟨_,p5h040⟩,⟨_,p5h041⟩⟩
    ⟨⟨_,p5h050⟩,⟨_,p5h051⟩⟩
    ⟨⟨_,p5h060⟩,⟨_,p5h061⟩⟩
    ⟨⟨_,p5h070⟩,⟨_,p5h071⟩⟩
    ⟨⟨_,p5h110⟩,⟨_,p5h111⟩⟩
    ⟨⟨_,p5h120⟩,⟨_,p5h121⟩⟩
    ⟨⟨_,p5h130⟩,⟨_,p5h131⟩⟩
    ⟨⟨_,p5h140⟩,⟨_,p5h141⟩⟩
    ⟨⟨_,p5h150⟩,⟨_,p5h151⟩⟩
    ⟨⟨_,p5h160⟩,⟨_,p5h161⟩⟩
    ⟨⟨_,p5h170⟩,⟨_,p5h171⟩⟩
    ⟨⟨_,p5h220⟩,⟨_,p5h221⟩⟩
    ⟨⟨_,p5h230⟩,⟨_,p5h231⟩⟩
    ⟨⟨_,p5h240⟩,⟨_,p5h241⟩⟩
    ⟨⟨_,p5h250⟩,⟨_,p5h251⟩⟩
    ⟨⟨_,p5h260⟩,⟨_,p5h261⟩⟩
    ⟨⟨_,p5h270⟩,⟨_,p5h271⟩⟩
    ⟨⟨_,p5h330⟩,⟨_,p5h331⟩⟩
    ⟨⟨_,p5h340⟩,⟨_,p5h341⟩⟩
    ⟨⟨_,p5h350⟩,⟨_,p5h351⟩⟩
    ⟨⟨_,p5h360⟩,⟨_,p5h361⟩⟩
    ⟨⟨_,p5h370⟩,⟨_,p5h371⟩⟩
    ⟨⟨_,p5h440⟩,⟨_,p5h441⟩⟩
    ⟨⟨_,p5h450⟩,⟨_,p5h451⟩⟩
    ⟨⟨_,p5h460⟩,⟨_,p5h461⟩⟩
    ⟨⟨_,p5h470⟩,⟨_,p5h471⟩⟩
    ⟨⟨_,p5h550⟩,⟨_,p5h551⟩⟩
    ⟨⟨_,p5h560⟩,⟨_,p5h561⟩⟩
    ⟨⟨_,p5h570⟩,⟨_,p5h571⟩⟩
    ⟨⟨_,p5h660⟩,⟨_,p5h661⟩⟩
    ⟨⟨_,p5h670⟩,⟨_,p5h671⟩⟩
    ⟨⟨_,p5h770⟩,⟨_,p5h771⟩⟩

end KuramotoCore.Round12.Rays.Cell22

#print axioms KuramotoCore.Round12.Rays.Cell22.p4checked
#print axioms KuramotoCore.Round12.Rays.Cell22.p5checked
