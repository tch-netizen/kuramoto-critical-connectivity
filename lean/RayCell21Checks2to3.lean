import RaysChecklist
import RayCell21Data

namespace KuramotoCore.Round12.Rays.Cell21

set_option maxRecDepth 35000
set_option maxHeartbeats 30000000
set_option Elab.async false

private theorem p2h000 :
    RaySign.check .leaf (form p2 false (0,false) (0,false)) := by
  decide +kernel

private theorem p2h001 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node false .leaf (.node false .leaf (.node true .leaf .leaf))) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) (form p2 true (0,false) (0,false)) := by
  decide +kernel

private theorem p2h010 :
    RaySign.check .leaf (form p2 false (0,false) (0,true)) := by
  decide +kernel

private theorem p2h011 :
    RaySign.check (.node false (.node false (.node false (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf .leaf))))))))) (.node true (.node true (.node false (.node false .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf) (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf)) .leaf)) .leaf) (.node true (.node true (.node false .leaf (.node true (.node true .leaf (.node true .leaf .leaf)) .leaf)) .leaf) .leaf)) (form p2 true (0,false) (0,true)) := by
  decide +kernel

private theorem p2h020 :
    RaySign.check .leaf (form p2 false (0,false) (1,false)) := by
  decide +kernel

private theorem p2h021 :
    RaySign.check (.node true (.node true (.node true (.node false (.node true (.node false (.node false .leaf (.node true .leaf (.node false (.node false .leaf .leaf) .leaf))) .leaf) (.node false .leaf .leaf)) (.node true (.node true .leaf (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf) (form p2 true (0,false) (1,false)) := by
  decide +kernel

private theorem p2h030 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true .leaf (.node true (.node false .leaf (.node true .leaf (.node true .leaf .leaf))) (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)))) (.node true .leaf (.node true .leaf (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) (.node true .leaf .leaf)))))) (.node false .leaf (.node false .leaf (.node true .leaf .leaf)))) (.node true .leaf (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) (.node true .leaf .leaf)) (.node false (.node true .leaf (.node true .leaf .leaf)) (.node true .leaf (.node true .leaf .leaf)))))) .leaf) (.node false (.node true (.node false .leaf (.node true (.node false .leaf (.node false .leaf (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf))) .leaf)) .leaf) (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) (form p2 false (0,false) (1,true)) := by
  decide +kernel

private theorem p2h031 :
    RaySign.check (.node true (.node false (.node true (.node true (.node true (.node false (.node true .leaf (.node false (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf) (.node true .leaf (.node false .leaf .leaf)))) (.node true .leaf (.node true .leaf (.node false .leaf .leaf)))) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node true .leaf (.node false .leaf .leaf))) (.node false (.node true (.node false (.node false .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf) (.node false (.node false .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf)) .leaf)) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf)) (.node false .leaf .leaf)) (form p2 true (0,false) (1,true)) := by
  decide +kernel

private theorem p2h040 :
    RaySign.check (.node false (.node true (.node true (.node true (.node true (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p2 false (0,false) (2,false)) := by
  decide +kernel

private theorem p2h041 :
    RaySign.check .leaf (form p2 true (0,false) (2,false)) := by
  decide +kernel

private theorem p2h050 :
    RaySign.check (.node true (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) (.node false (.node false (.node true .leaf (.node true .leaf (.node false (.node true .leaf (.node false (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf)) .leaf))) .leaf) .leaf)) (form p2 false (0,false) (2,true)) := by
  decide +kernel

private theorem p2h051 :
    RaySign.check (.node false (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf (.node false .leaf .leaf)))))))) .leaf) (form p2 true (0,false) (2,true)) := by
  decide +kernel

private theorem p2h060 :
    RaySign.check .leaf (form p2 false (0,false) (3,false)) := by
  decide +kernel

private theorem p2h061 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node true (.node true .leaf (.node false (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) (.node false .leaf .leaf))) (.node true (.node true (.node false (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf)) .leaf) .leaf) (.node true .leaf (.node false (.node true (.node false .leaf (.node false .leaf .leaf)) .leaf) .leaf))) .leaf) .leaf) (.node false .leaf (.node false .leaf (.node true (.node true (.node false .leaf (.node false .leaf (.node true (.node true .leaf (.node false .leaf (.node true .leaf .leaf))) .leaf))) .leaf) .leaf)))) (form p2 true (0,false) (3,false)) := by
  decide +kernel

private theorem p2h070 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true .leaf (.node true .leaf .leaf)) (.node true .leaf (.node true (.node false (.node true .leaf (.node true (.node false .leaf .leaf) (.node false .leaf (.node false .leaf .leaf)))) .leaf) (.node false (.node false .leaf .leaf) .leaf)))) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) (.node false (.node false .leaf (.node true (.node false (.node false .leaf (.node true (.node false .leaf .leaf) (.node true (.node false .leaf .leaf) .leaf))) (.node false (.node true .leaf (.node true .leaf .leaf)) .leaf)) .leaf)) .leaf)) .leaf) .leaf) (.node false .leaf (.node true (.node true .leaf (.node true .leaf .leaf)) .leaf))) .leaf) (form p2 false (0,false) (3,true)) := by
  decide +kernel

private theorem p2h071 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false .leaf (.node false (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p2 true (0,false) (3,true)) := by
  decide +kernel

private theorem p2h110 :
    RaySign.check .leaf (form p2 false (0,true) (0,true)) := by
  decide +kernel

private theorem p2h111 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf) (.node false .leaf (.node false (.node true .leaf .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) (form p2 true (0,true) (0,true)) := by
  decide +kernel

private theorem p2h120 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)))) .leaf) (.node true (.node true .leaf .leaf) (.node false (.node false .leaf .leaf) .leaf))) .leaf) (.node false .leaf (.node false (.node true (.node false (.node false (.node true .leaf .leaf) (.node true .leaf (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf))) (.node false (.node true .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf)) .leaf) .leaf))) .leaf) (.node false (.node true .leaf (.node false .leaf (.node true (.node false (.node true .leaf (.node false .leaf (.node true (.node false .leaf .leaf) .leaf))) .leaf) .leaf))) .leaf)) .leaf) (.node true (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (form p2 false (0,true) (1,false)) := by
  decide +kernel

private theorem p2h121 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node true (.node false (.node false .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p2 true (0,true) (1,false)) := by
  decide +kernel

private theorem p2h130 :
    RaySign.check .leaf (form p2 false (0,true) (1,true)) := by
  decide +kernel

private theorem p2h131 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true .leaf (.node false (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) (.node false (.node true (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf)) .leaf) .leaf) (form p2 true (0,true) (1,true)) := by
  decide +kernel

private theorem p2h140 :
    RaySign.check (.node false (.node false (.node false (.node false (.node true (.node false (.node true .leaf .leaf) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) (.node true (.node true .leaf .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (form p2 false (0,true) (2,false)) := by
  decide +kernel

private theorem p2h141 :
    RaySign.check (.node true .leaf (.node true .leaf (.node true .leaf (.node false (.node true .leaf (.node false (.node true .leaf (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf .leaf))))) .leaf)) .leaf)))) (form p2 true (0,true) (2,false)) := by
  decide +kernel

private theorem p2h150 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) (.node false .leaf .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf)) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) (form p2 false (0,true) (2,true)) := by
  decide +kernel

private theorem p2h151 :
    RaySign.check .leaf (form p2 true (0,true) (2,true)) := by
  decide +kernel

private theorem p2h160 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node false (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) (.node false .leaf (.node true (.node false .leaf (.node true .leaf (.node false (.node true (.node false .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf) (.node true .leaf .leaf)))) .leaf))) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) (form p2 false (0,true) (3,false)) := by
  decide +kernel

private theorem p2h161 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false .leaf .leaf) (.node false (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p2 true (0,true) (3,false)) := by
  decide +kernel

private theorem p2h170 :
    RaySign.check .leaf (form p2 false (0,true) (3,true)) := by
  decide +kernel

private theorem p2h171 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) (.node false (.node false .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf)) (.node true (.node false .leaf .leaf) (.node false .leaf (.node false .leaf (.node false .leaf .leaf))))) (.node true (.node true .leaf .leaf) .leaf)) (.node true (.node true (.node true (.node true (.node false (.node true .leaf (.node false (.node false .leaf (.node true .leaf .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) (form p2 true (0,true) (3,true)) := by
  decide +kernel

private theorem p2h220 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p2 false (1,false) (1,false)) := by
  decide +kernel

private theorem p2h221 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) (.node false .leaf (.node false .leaf .leaf))) (.node true (.node false .leaf .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) .leaf) .leaf) (form p2 true (1,false) (1,false)) := by
  decide +kernel

private theorem p2h230 :
    RaySign.check .leaf (form p2 false (1,false) (1,true)) := by
  decide +kernel

private theorem p2h231 :
    RaySign.check (.node true (.node false (.node true (.node true (.node true .leaf (.node false .leaf (.node false .leaf (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf)))) (.node true (.node false (.node false (.node false (.node false .leaf (.node false (.node true .leaf .leaf) (.node true .leaf .leaf))) .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf))) (.node false .leaf .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (.node false (.node false (.node false (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf)) (form p2 true (1,false) (1,true)) := by
  decide +kernel

private theorem p2h240 :
    RaySign.check .leaf (form p2 false (1,false) (2,false)) := by
  decide +kernel

private theorem p2h241 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true (.node false .leaf .leaf) (.node false (.node false .leaf (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf)) .leaf)) .leaf)) .leaf) (.node false (.node false (.node true .leaf (.node true .leaf (.node true .leaf (.node false .leaf (.node true .leaf (.node false .leaf (.node false .leaf .leaf))))))) .leaf) .leaf)) (.node true .leaf .leaf)) (form p2 true (1,false) (2,false)) := by
  decide +kernel

private theorem p2h250 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true .leaf (.node true (.node false .leaf (.node true .leaf (.node true (.node false .leaf (.node false .leaf (.node false .leaf .leaf))) .leaf))) .leaf)) (.node true .leaf (.node true (.node false (.node true .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf))) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p2 false (1,false) (2,true)) := by
  decide +kernel

private theorem p2h251 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node false (.node false (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) (.node true (.node true (.node false (.node true .leaf (.node false .leaf (.node false .leaf .leaf))) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) (form p2 true (1,false) (2,true)) := by
  decide +kernel

private theorem p2h260 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) (.node false .leaf (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf))) .leaf)) .leaf) .leaf) (.node false .leaf (.node false .leaf (.node true (.node true (.node true .leaf (.node true .leaf .leaf)) .leaf) .leaf)))) .leaf) (form p2 false (1,false) (3,false)) := by
  decide +kernel

private theorem p2h261 :
    RaySign.check .leaf (form p2 true (1,false) (3,false)) := by
  decide +kernel

private theorem p2h270 :
    RaySign.check (.node false (.node false (.node false (.node false (.node true (.node true (.node false (.node true (.node false .leaf (.node false (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (form p2 false (1,false) (3,true)) := by
  decide +kernel

private theorem p2h271 :
    RaySign.check (.node true .leaf (.node false (.node false (.node false .leaf (.node true .leaf (.node false (.node false .leaf .leaf) .leaf))) .leaf) .leaf)) (form p2 true (1,false) (3,true)) := by
  decide +kernel

private theorem p2h330 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p2 false (1,true) (1,true)) := by
  decide +kernel

private theorem p2h331 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf) (.node true .leaf .leaf)) (.node true .leaf .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node false (.node false (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf) (.node false .leaf .leaf))) (.node true (.node true (.node true (.node false (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) (form p2 true (1,true) (1,true)) := by
  decide +kernel

private theorem p2h340 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node false (.node true (.node false (.node true .leaf (.node true .leaf (.node false .leaf (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf)))) (.node true .leaf (.node true .leaf .leaf))) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) (.node false (.node false .leaf (.node false .leaf (.node true (.node false .leaf (.node true .leaf (.node false .leaf (.node true .leaf (.node true .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf))))))) (.node false .leaf .leaf)))) (.node true .leaf .leaf))) .leaf) (.node true .leaf (.node true .leaf (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf)))) .leaf) (.node false .leaf (.node false .leaf (.node true (.node true (.node true .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)))))))) .leaf) .leaf)))) (form p2 false (1,true) (2,false)) := by
  decide +kernel

private theorem p2h341 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node false .leaf (.node false (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p2 true (1,true) (2,false)) := by
  decide +kernel

private theorem p2h350 :
    RaySign.check (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) (form p2 false (1,true) (2,true)) := by
  decide +kernel

private theorem p2h351 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node false .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)))) .leaf) .leaf) .leaf) (.node false .leaf (.node false .leaf (.node true (.node true (.node true (.node true .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf)))) (form p2 true (1,true) (2,true)) := by
  decide +kernel

private theorem p2h360 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node true (.node true (.node false (.node false (.node false (.node true .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf) (.node true .leaf (.node false (.node false .leaf .leaf) .leaf))) .leaf) .leaf) (.node false (.node true .leaf (.node false .leaf (.node true .leaf .leaf))) .leaf)) (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) (form p2 false (1,true) (3,false)) := by
  decide +kernel

private theorem p2h361 :
    RaySign.check .leaf (form p2 true (1,true) (3,false)) := by
  decide +kernel

private theorem p2h370 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node false (.node true (.node true (.node false .leaf (.node false .leaf .leaf)) (.node false .leaf (.node false .leaf .leaf))) .leaf) (.node false (.node true (.node true .leaf .leaf) .leaf) .leaf)) (.node false .leaf .leaf)) .leaf) (.node true (.node true .leaf .leaf) .leaf)) .leaf) (.node true (.node true (.node true (.node true (.node false (.node true .leaf (.node false (.node false .leaf (.node false (.node true .leaf .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) (form p2 false (1,true) (3,true)) := by
  decide +kernel

private theorem p2h371 :
    RaySign.check .leaf (form p2 true (1,true) (3,true)) := by
  decide +kernel

private theorem p2h440 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p2 false (2,false) (2,false)) := by
  decide +kernel

private theorem p2h441 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node false .leaf (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf (.node true (.node false .leaf .leaf) .leaf))) .leaf) .leaf))) (.node true .leaf .leaf)) (.node false .leaf .leaf)) .leaf) .leaf) (form p2 true (2,false) (2,false)) := by
  decide +kernel

private theorem p2h450 :
    RaySign.check .leaf (form p2 false (2,false) (2,true)) := by
  decide +kernel

private theorem p2h451 :
    RaySign.check (.node true (.node true (.node true (.node false (.node true (.node false (.node true .leaf (.node false (.node false (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) (.node false (.node false .leaf .leaf) .leaf)) (.node true .leaf (.node false (.node true (.node false (.node true (.node false .leaf (.node true .leaf (.node false (.node true .leaf .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf))) .leaf) (.node false (.node false (.node true .leaf (.node false (.node false (.node false (.node true (.node false (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) (.node false .leaf .leaf)) (form p2 true (2,false) (2,true)) := by
  decide +kernel

private theorem p2h460 :
    RaySign.check (.node true (.node true .leaf .leaf) .leaf) (form p2 false (2,false) (3,false)) := by
  decide +kernel

private theorem p2h461 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node false (.node true (.node false .leaf (.node true (.node false .leaf .leaf) (.node false (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf))) .leaf) .leaf)) (.node true (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.node true .leaf .leaf)) (form p2 true (2,false) (3,false)) := by
  decide +kernel

private theorem p2h470 :
    RaySign.check (.node true (.node true (.node false (.node true (.node true (.node false .leaf .leaf) (.node false (.node false (.node false (.node true (.node false .leaf (.node true .leaf (.node false (.node true (.node false (.node true .leaf .leaf) (.node true .leaf (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf))) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p2 false (2,false) (3,true)) := by
  decide +kernel

private theorem p2h471 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p2 true (2,false) (3,true)) := by
  decide +kernel

private theorem p2h550 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p2 false (2,true) (2,true)) := by
  decide +kernel

private theorem p2h551 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node false (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)) (.node false (.node true .leaf .leaf) .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p2 true (2,true) (2,true)) := by
  decide +kernel

private theorem p2h560 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node true .leaf (.node true .leaf .leaf)) (.node true .leaf (.node true (.node false (.node false (.node true .leaf (.node false (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf)) .leaf) .leaf) .leaf))) .leaf) .leaf) (.node true (.node true .leaf (.node false .leaf (.node false (.node true .leaf (.node false .leaf (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf))) .leaf))) (.node true (.node false .leaf .leaf) .leaf))) .leaf) (.node false (.node false (.node true (.node true .leaf (.node false .leaf (.node false .leaf .leaf))) (.node true (.node false .leaf (.node false (.node true (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true (.node true .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf)) .leaf) .leaf)) (form p2 false (2,true) (3,false)) := by
  decide +kernel

private theorem p2h561 :
    RaySign.check (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) (.node false .leaf .leaf)) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node true (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) .leaf) .leaf) (form p2 true (2,true) (3,false)) := by
  decide +kernel

private theorem p2h570 :
    RaySign.check .leaf (form p2 false (2,true) (3,true)) := by
  decide +kernel

private theorem p2h571 :
    RaySign.check (.node true (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) (.node true (.node false (.node true .leaf (.node false .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf))) .leaf) (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf))) .leaf) (.node false (.node false (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf)) (.node false .leaf .leaf)) (form p2 true (2,true) (3,true)) := by
  decide +kernel

private theorem p2h660 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node true (.node true (.node true (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p2 false (3,false) (3,false)) := by
  decide +kernel

private theorem p2h661 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p2 true (3,false) (3,false)) := by
  decide +kernel

private theorem p2h670 :
    RaySign.check .leaf (form p2 false (3,false) (3,true)) := by
  decide +kernel

private theorem p2h671 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node false (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node false (.node true (.node false .leaf (.node false .leaf (.node false (.node true .leaf (.node true .leaf .leaf)) .leaf))) .leaf) .leaf)) .leaf) (.node true (.node true (.node true (.node false .leaf (.node true (.node false .leaf (.node false (.node true .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf)) .leaf)) .leaf) .leaf) .leaf)) .leaf) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) (form p2 true (3,false) (3,true)) := by
  decide +kernel

private theorem p2h770 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p2 false (3,true) (3,true)) := by
  decide +kernel

private theorem p2h771 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node false .leaf (.node false .leaf (.node true .leaf (.node false .leaf .leaf)))) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p2 true (3,true) (3,true)) := by
  decide +kernel

theorem p2checked : Checked p2 :=
  checked_of_pass
    ⟨⟨_,p2h000⟩,⟨_,p2h001⟩⟩
    ⟨⟨_,p2h010⟩,⟨_,p2h011⟩⟩
    ⟨⟨_,p2h020⟩,⟨_,p2h021⟩⟩
    ⟨⟨_,p2h030⟩,⟨_,p2h031⟩⟩
    ⟨⟨_,p2h040⟩,⟨_,p2h041⟩⟩
    ⟨⟨_,p2h050⟩,⟨_,p2h051⟩⟩
    ⟨⟨_,p2h060⟩,⟨_,p2h061⟩⟩
    ⟨⟨_,p2h070⟩,⟨_,p2h071⟩⟩
    ⟨⟨_,p2h110⟩,⟨_,p2h111⟩⟩
    ⟨⟨_,p2h120⟩,⟨_,p2h121⟩⟩
    ⟨⟨_,p2h130⟩,⟨_,p2h131⟩⟩
    ⟨⟨_,p2h140⟩,⟨_,p2h141⟩⟩
    ⟨⟨_,p2h150⟩,⟨_,p2h151⟩⟩
    ⟨⟨_,p2h160⟩,⟨_,p2h161⟩⟩
    ⟨⟨_,p2h170⟩,⟨_,p2h171⟩⟩
    ⟨⟨_,p2h220⟩,⟨_,p2h221⟩⟩
    ⟨⟨_,p2h230⟩,⟨_,p2h231⟩⟩
    ⟨⟨_,p2h240⟩,⟨_,p2h241⟩⟩
    ⟨⟨_,p2h250⟩,⟨_,p2h251⟩⟩
    ⟨⟨_,p2h260⟩,⟨_,p2h261⟩⟩
    ⟨⟨_,p2h270⟩,⟨_,p2h271⟩⟩
    ⟨⟨_,p2h330⟩,⟨_,p2h331⟩⟩
    ⟨⟨_,p2h340⟩,⟨_,p2h341⟩⟩
    ⟨⟨_,p2h350⟩,⟨_,p2h351⟩⟩
    ⟨⟨_,p2h360⟩,⟨_,p2h361⟩⟩
    ⟨⟨_,p2h370⟩,⟨_,p2h371⟩⟩
    ⟨⟨_,p2h440⟩,⟨_,p2h441⟩⟩
    ⟨⟨_,p2h450⟩,⟨_,p2h451⟩⟩
    ⟨⟨_,p2h460⟩,⟨_,p2h461⟩⟩
    ⟨⟨_,p2h470⟩,⟨_,p2h471⟩⟩
    ⟨⟨_,p2h550⟩,⟨_,p2h551⟩⟩
    ⟨⟨_,p2h560⟩,⟨_,p2h561⟩⟩
    ⟨⟨_,p2h570⟩,⟨_,p2h571⟩⟩
    ⟨⟨_,p2h660⟩,⟨_,p2h661⟩⟩
    ⟨⟨_,p2h670⟩,⟨_,p2h671⟩⟩
    ⟨⟨_,p2h770⟩,⟨_,p2h771⟩⟩

private theorem p3h000 :
    RaySign.check .leaf (form p3 false (0,false) (0,false)) := by
  decide +kernel

private theorem p3h001 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node false .leaf .leaf) (.node true .leaf .leaf)) .leaf) (.node false .leaf .leaf)) (.node true (.node false .leaf .leaf) (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf))) (.node true (.node true (.node true (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf)) .leaf) (.node true .leaf .leaf)) (form p3 true (0,false) (0,false)) := by
  decide +kernel

private theorem p3h010 :
    RaySign.check .leaf (form p3 false (0,false) (0,true)) := by
  decide +kernel

private theorem p3h011 :
    RaySign.check (.node true (.node true (.node false (.node true (.node true (.node false (.node false .leaf .leaf) (.node false (.node false .leaf .leaf) .leaf)) (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) (.node true .leaf .leaf)) .leaf)) .leaf) (.node true (.node true .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node false .leaf (.node true (.node true .leaf .leaf) .leaf))))))) .leaf)) .leaf) (.node false (.node false (.node true .leaf (.node true .leaf (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf))) .leaf) .leaf)) (form p3 true (0,false) (0,true)) := by
  decide +kernel

private theorem p3h020 :
    RaySign.check .leaf (form p3 false (0,false) (1,false)) := by
  decide +kernel

private theorem p3h021 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) (.node false .leaf (.node true (.node false .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf))) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) (.node true (.node true (.node true (.node true .leaf (.node false .leaf (.node false (.node true .leaf .leaf) .leaf))) .leaf) .leaf) .leaf)) (form p3 true (0,false) (1,false)) := by
  decide +kernel

private theorem p3h030 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node false .leaf (.node false (.node true .leaf .leaf) (.node false .leaf .leaf))) (.node false .leaf (.node false .leaf (.node true (.node true (.node false (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf) (.node true .leaf (.node true (.node false .leaf .leaf) (.node false (.node false .leaf .leaf) .leaf)))) (.node false .leaf (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf))) .leaf)))) (.node true .leaf (.node false (.node false (.node true (.node false (.node true .leaf (.node true .leaf .leaf)) .leaf) (.node true (.node false .leaf (.node false .leaf .leaf)) (.node false .leaf .leaf))) (.node true .leaf (.node true .leaf (.node false (.node true (.node true .leaf (.node false .leaf .leaf)) (.node true (.node false .leaf .leaf) (.node false .leaf .leaf))) .leaf)))) .leaf))) .leaf) (.node false (.node false .leaf (.node true (.node false (.node false .leaf (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf)) (.node false (.node true .leaf .leaf) .leaf)) .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p3 false (0,false) (1,true)) := by
  decide +kernel

private theorem p3h031 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node true .leaf .leaf) (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) (form p3 true (0,false) (1,true)) := by
  decide +kernel

private theorem p3h040 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) (form p3 false (0,false) (2,false)) := by
  decide +kernel

private theorem p3h041 :
    RaySign.check .leaf (form p3 true (0,false) (2,false)) := by
  decide +kernel

private theorem p3h050 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p3 false (0,false) (2,true)) := by
  decide +kernel

private theorem p3h051 :
    RaySign.check .leaf (form p3 true (0,false) (2,true)) := by
  decide +kernel

private theorem p3h060 :
    RaySign.check .leaf (form p3 false (0,false) (3,false)) := by
  decide +kernel

private theorem p3h061 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node true .leaf .leaf) (.node true (.node false .leaf .leaf) .leaf)) (.node true .leaf .leaf)) (.node false .leaf .leaf)) (.node true (.node true .leaf (.node false (.node true .leaf .leaf) .leaf)) .leaf)) (.node false (.node true (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf)) (.node true .leaf (.node true (.node true .leaf (.node true .leaf .leaf)) .leaf))) (.node false .leaf .leaf)) (form p3 true (0,false) (3,false)) := by
  decide +kernel

private theorem p3h070 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node true (.node false .leaf (.node false (.node true .leaf .leaf) .leaf)) (.node false .leaf (.node false (.node true (.node true .leaf .leaf) .leaf) (.node true (.node true (.node false (.node true .leaf (.node true (.node false .leaf .leaf) (.node false .leaf .leaf))) (.node true .leaf (.node true .leaf (.node false .leaf .leaf)))) (.node false .leaf (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf))) .leaf)))) (.node true .leaf (.node false (.node false (.node true (.node true .leaf (.node false .leaf .leaf)) .leaf) (.node true .leaf .leaf)) .leaf))) .leaf) (.node false (.node false .leaf (.node true (.node false .leaf (.node false (.node true .leaf .leaf) (.node true .leaf (.node true .leaf .leaf)))) .leaf)) (.node false (.node true (.node false (.node false (.node true .leaf (.node true .leaf (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)))) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf))) (.node true (.node false .leaf .leaf) .leaf)) (.node true .leaf (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)))) .leaf) (.node true .leaf .leaf)) (form p3 false (0,false) (3,true)) := by
  decide +kernel

private theorem p3h071 :
    RaySign.check (.node true (.node false (.node true (.node true (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf)) (.node false (.node false (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p3 true (0,false) (3,true)) := by
  decide +kernel

private theorem p3h110 :
    RaySign.check .leaf (form p3 false (0,true) (0,true)) := by
  decide +kernel

private theorem p3h111 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false .leaf .leaf)) (.node true .leaf .leaf)) (.node false .leaf .leaf)) .leaf) .leaf) (form p3 true (0,true) (0,true)) := by
  decide +kernel

private theorem p3h120 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node false .leaf (.node false (.node true .leaf (.node true .leaf .leaf)) .leaf)) (.node false .leaf (.node false .leaf (.node true (.node true (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) (.node true .leaf .leaf)) .leaf) .leaf)))) (.node true .leaf (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf))) .leaf) (.node false (.node true .leaf .leaf) (.node true (.node false (.node true .leaf (.node false (.node true .leaf .leaf) (.node true .leaf .leaf))) .leaf) (.node false .leaf .leaf)))) .leaf) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf)) (.node false .leaf .leaf)) (.node false (.node true .leaf (.node false (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf)) (form p3 false (0,true) (1,false)) := by
  decide +kernel

private theorem p3h121 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p3 true (0,true) (1,false)) := by
  decide +kernel

private theorem p3h130 :
    RaySign.check .leaf (form p3 false (0,true) (1,true)) := by
  decide +kernel

private theorem p3h131 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) (.node false .leaf (.node false (.node true .leaf .leaf) .leaf))) .leaf) .leaf) .leaf) (.node true (.node true (.node true (.node true .leaf (.node false .leaf (.node false (.node true .leaf (.node false .leaf (.node false (.node true .leaf .leaf) .leaf))) .leaf))) .leaf) .leaf) .leaf)) (form p3 true (0,true) (1,true)) := by
  decide +kernel

private theorem p3h140 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (form p3 false (0,true) (2,false)) := by
  decide +kernel

private theorem p3h141 :
    RaySign.check (.node false (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)))))))) .leaf) (form p3 true (0,true) (2,false)) := by
  decide +kernel

private theorem p3h150 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node true (.node true (.node false (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf))) (.node true (.node true .leaf .leaf) .leaf)) (.node false (.node false (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf)) .leaf) (form p3 false (0,true) (2,true)) := by
  decide +kernel

private theorem p3h151 :
    RaySign.check .leaf (form p3 true (0,true) (2,true)) := by
  decide +kernel

private theorem p3h160 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true .leaf (.node false .leaf (.node true .leaf .leaf))) .leaf)) (.node false .leaf (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)))) (.node true .leaf (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf))) .leaf) (.node false (.node false .leaf (.node true (.node false (.node false (.node true (.node true .leaf .leaf) .leaf) (.node true (.node false (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p3 false (0,true) (3,false)) := by
  decide +kernel

private theorem p3h161 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (form p3 true (0,true) (3,false)) := by
  decide +kernel

private theorem p3h170 :
    RaySign.check .leaf (form p3 false (0,true) (3,true)) := by
  decide +kernel

private theorem p3h171 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) (.node false (.node true .leaf .leaf) .leaf)) .leaf) .leaf) (.node true (.node true (.node true (.node false .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf) .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (form p3 true (0,true) (3,true)) := by
  decide +kernel

private theorem p3h220 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p3 false (1,false) (1,false)) := by
  decide +kernel

private theorem p3h221 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) (.node false .leaf (.node false (.node true (.node false (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) (form p3 true (1,false) (1,false)) := by
  decide +kernel

private theorem p3h230 :
    RaySign.check .leaf (form p3 false (1,false) (1,true)) := by
  decide +kernel

private theorem p3h231 :
    RaySign.check (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf) (.node false .leaf .leaf)) (.node true (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf)) .leaf) (.node true (.node true (.node true .leaf (.node true (.node false .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf)) .leaf) .leaf)) (.node false .leaf .leaf)) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf)) (form p3 true (1,false) (1,true)) := by
  decide +kernel

private theorem p3h240 :
    RaySign.check .leaf (form p3 false (1,false) (2,false)) := by
  decide +kernel

private theorem p3h241 :
    RaySign.check (.node true (.node false (.node false (.node false (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) (.node true (.node true .leaf (.node true (.node false .leaf .leaf) (.node false (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) (.node true .leaf .leaf)))) .leaf)) (.node false .leaf .leaf)) (form p3 true (1,false) (2,false)) := by
  decide +kernel

private theorem p3h250 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false .leaf (.node false (.node true .leaf .leaf) (.node true .leaf (.node true (.node true (.node false (.node true (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf)))) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p3 false (1,false) (2,true)) := by
  decide +kernel

private theorem p3h251 :
    RaySign.check (.node false (.node false (.node true (.node false (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p3 true (1,false) (2,true)) := by
  decide +kernel

private theorem p3h260 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (.node false .leaf .leaf)) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) .leaf) (form p3 false (1,false) (3,false)) := by
  decide +kernel

private theorem p3h261 :
    RaySign.check .leaf (form p3 true (1,false) (3,false)) := by
  decide +kernel

private theorem p3h270 :
    RaySign.check (.node false (.node false (.node false (.node true (.node true (.node false (.node true (.node true .leaf .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p3 false (1,false) (3,true)) := by
  decide +kernel

private theorem p3h271 :
    RaySign.check (.node false (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false .leaf (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf)))))) .leaf) (form p3 true (1,false) (3,true)) := by
  decide +kernel

private theorem p3h330 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p3 false (1,true) (1,true)) := by
  decide +kernel

private theorem p3h331 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) (.node true (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p3 true (1,true) (1,true)) := by
  decide +kernel

private theorem p3h340 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false (.node false (.node false (.node true (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf .leaf)))))) .leaf) (.node true (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf .leaf)))) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node false .leaf (.node true (.node false (.node false .leaf (.node true (.node false (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) .leaf)) .leaf) .leaf))) (.node false (.node true .leaf (.node true .leaf (.node false (.node true .leaf (.node false (.node false .leaf (.node false .leaf .leaf)) .leaf)) .leaf))) .leaf)) .leaf) (form p3 false (1,true) (2,false)) := by
  decide +kernel

private theorem p3h341 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf) (.node false (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p3 true (1,true) (2,false)) := by
  decide +kernel

private theorem p3h350 :
    RaySign.check (.node true (.node true .leaf .leaf) .leaf) (form p3 false (1,true) (2,true)) := by
  decide +kernel

private theorem p3h351 :
    RaySign.check (.node true (.node true (.node false (.node false (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node false .leaf (.node false .leaf (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)))) .leaf) (form p3 true (1,true) (2,true)) := by
  decide +kernel

private theorem p3h360 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node false .leaf .leaf) (.node true (.node true .leaf .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)) .leaf) (.node true .leaf .leaf)) .leaf) (form p3 false (1,true) (3,false)) := by
  decide +kernel

private theorem p3h361 :
    RaySign.check .leaf (form p3 true (1,true) (3,false)) := by
  decide +kernel

private theorem p3h370 :
    RaySign.check (.node true (.node true (.node false (.node true (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) (.node true .leaf .leaf)) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) (form p3 false (1,true) (3,true)) := by
  decide +kernel

private theorem p3h371 :
    RaySign.check .leaf (form p3 true (1,true) (3,true)) := by
  decide +kernel

private theorem p3h440 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p3 false (2,false) (2,false)) := by
  decide +kernel

private theorem p3h441 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node false (.node false (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p3 true (2,false) (2,false)) := by
  decide +kernel

private theorem p3h450 :
    RaySign.check .leaf (form p3 false (2,false) (2,true)) := by
  decide +kernel

private theorem p3h451 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node false (.node true .leaf (.node true (.node true (.node false (.node true .leaf .leaf) (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) (.node true (.node true (.node true (.node true .leaf (.node true .leaf (.node true (.node true .leaf .leaf) .leaf))) .leaf) .leaf) .leaf)) (form p3 true (2,false) (2,true)) := by
  decide +kernel

private theorem p3h460 :
    RaySign.check (.node true (.node false .leaf .leaf) .leaf) (form p3 false (2,false) (3,false)) := by
  decide +kernel

private theorem p3h461 :
    RaySign.check (.node false (.node false (.node true (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node true .leaf (.node false .leaf (.node false .leaf .leaf)))))))) .leaf) .leaf) (form p3 true (2,false) (3,false)) := by
  decide +kernel

private theorem p3h470 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node true .leaf (.node false .leaf (.node false (.node true .leaf (.node true .leaf .leaf)) (.node true .leaf (.node true .leaf (.node true (.node false (.node true .leaf (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)))))) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (form p3 false (2,false) (3,true)) := by
  decide +kernel

private theorem p3h471 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node true (.node false .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p3 true (2,false) (3,true)) := by
  decide +kernel

private theorem p3h550 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node true (.node true (.node false (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p3 false (2,true) (2,true)) := by
  decide +kernel

private theorem p3h551 :
    RaySign.check (.node true (.node false (.node true (.node false (.node true (.node false (.node true (.node false (.node false (.node false (.node true (.node true (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p3 true (2,true) (2,true)) := by
  decide +kernel

private theorem p3h560 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false .leaf (.node false (.node true (.node true .leaf (.node false (.node true .leaf (.node true (.node false .leaf (.node false .leaf (.node true .leaf (.node false .leaf .leaf)))) .leaf)) (.node true .leaf .leaf))) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (.node true (.node true (.node true (.node true (.node false .leaf (.node false .leaf (.node true .leaf (.node false .leaf (.node false .leaf (.node true .leaf (.node true .leaf .leaf))))))) .leaf) .leaf) .leaf) .leaf)) (form p3 false (2,true) (3,false)) := by
  decide +kernel

private theorem p3h561 :
    RaySign.check (.node false (.node true (.node true (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p3 true (2,true) (3,false)) := by
  decide +kernel

private theorem p3h570 :
    RaySign.check .leaf (form p3 false (2,true) (3,true)) := by
  decide +kernel

private theorem p3h571 :
    RaySign.check (.node true (.node true (.node true (.node false (.node true (.node false (.node true .leaf .leaf) (.node true (.node false .leaf .leaf) (.node false .leaf .leaf))) .leaf) .leaf) .leaf) .leaf) (.node false (.node false (.node false .leaf (.node true (.node false (.node true .leaf (.node false (.node true .leaf (.node false .leaf (.node false .leaf .leaf))) .leaf)) .leaf) .leaf)) .leaf) .leaf)) (form p3 true (2,true) (3,true)) := by
  decide +kernel

private theorem p3h660 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p3 false (3,false) (3,false)) := by
  decide +kernel

private theorem p3h661 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p3 true (3,false) (3,false)) := by
  decide +kernel

private theorem p3h670 :
    RaySign.check .leaf (form p3 false (3,false) (3,true)) := by
  decide +kernel

private theorem p3h671 :
    RaySign.check (.node false (.node false (.node false (.node false (.node true (.node true (.node false .leaf (.node true (.node false .leaf (.node false (.node true .leaf .leaf) (.node true .leaf .leaf))) .leaf)) .leaf) .leaf) (.node true (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf))) .leaf) .leaf) .leaf) (form p3 true (3,false) (3,true)) := by
  decide +kernel

private theorem p3h770 :
    RaySign.check (.node false (.node true (.node true (.node false (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (form p3 false (3,true) (3,true)) := by
  decide +kernel

private theorem p3h771 :
    RaySign.check (.node false (.node true (.node false (.node true (.node true (.node false (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) (.node false .leaf .leaf)) (.node true (.node false (.node false .leaf .leaf) .leaf) (.node false (.node false (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf))) (.node true (.node true (.node true (.node false .leaf (.node true .leaf (.node false (.node false .leaf .leaf) .leaf))) (.node false .leaf .leaf)) .leaf) .leaf)) .leaf) (.node true .leaf .leaf)) (form p3 true (3,true) (3,true)) := by
  decide +kernel

theorem p3checked : Checked p3 :=
  checked_of_pass
    ⟨⟨_,p3h000⟩,⟨_,p3h001⟩⟩
    ⟨⟨_,p3h010⟩,⟨_,p3h011⟩⟩
    ⟨⟨_,p3h020⟩,⟨_,p3h021⟩⟩
    ⟨⟨_,p3h030⟩,⟨_,p3h031⟩⟩
    ⟨⟨_,p3h040⟩,⟨_,p3h041⟩⟩
    ⟨⟨_,p3h050⟩,⟨_,p3h051⟩⟩
    ⟨⟨_,p3h060⟩,⟨_,p3h061⟩⟩
    ⟨⟨_,p3h070⟩,⟨_,p3h071⟩⟩
    ⟨⟨_,p3h110⟩,⟨_,p3h111⟩⟩
    ⟨⟨_,p3h120⟩,⟨_,p3h121⟩⟩
    ⟨⟨_,p3h130⟩,⟨_,p3h131⟩⟩
    ⟨⟨_,p3h140⟩,⟨_,p3h141⟩⟩
    ⟨⟨_,p3h150⟩,⟨_,p3h151⟩⟩
    ⟨⟨_,p3h160⟩,⟨_,p3h161⟩⟩
    ⟨⟨_,p3h170⟩,⟨_,p3h171⟩⟩
    ⟨⟨_,p3h220⟩,⟨_,p3h221⟩⟩
    ⟨⟨_,p3h230⟩,⟨_,p3h231⟩⟩
    ⟨⟨_,p3h240⟩,⟨_,p3h241⟩⟩
    ⟨⟨_,p3h250⟩,⟨_,p3h251⟩⟩
    ⟨⟨_,p3h260⟩,⟨_,p3h261⟩⟩
    ⟨⟨_,p3h270⟩,⟨_,p3h271⟩⟩
    ⟨⟨_,p3h330⟩,⟨_,p3h331⟩⟩
    ⟨⟨_,p3h340⟩,⟨_,p3h341⟩⟩
    ⟨⟨_,p3h350⟩,⟨_,p3h351⟩⟩
    ⟨⟨_,p3h360⟩,⟨_,p3h361⟩⟩
    ⟨⟨_,p3h370⟩,⟨_,p3h371⟩⟩
    ⟨⟨_,p3h440⟩,⟨_,p3h441⟩⟩
    ⟨⟨_,p3h450⟩,⟨_,p3h451⟩⟩
    ⟨⟨_,p3h460⟩,⟨_,p3h461⟩⟩
    ⟨⟨_,p3h470⟩,⟨_,p3h471⟩⟩
    ⟨⟨_,p3h550⟩,⟨_,p3h551⟩⟩
    ⟨⟨_,p3h560⟩,⟨_,p3h561⟩⟩
    ⟨⟨_,p3h570⟩,⟨_,p3h571⟩⟩
    ⟨⟨_,p3h660⟩,⟨_,p3h661⟩⟩
    ⟨⟨_,p3h670⟩,⟨_,p3h671⟩⟩
    ⟨⟨_,p3h770⟩,⟨_,p3h771⟩⟩

end KuramotoCore.Round12.Rays.Cell21

#print axioms KuramotoCore.Round12.Rays.Cell21.p2checked
#print axioms KuramotoCore.Round12.Rays.Cell21.p3checked
