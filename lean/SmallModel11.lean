import SmallModelPack
import SmallSchur11

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open SmallSign

def bounds11 : Bounds where
  x0 := ![Coeff.rat (124363503354167) 125000000000000,Coeff.rat (251354014937501) 500000000000000,Coeff.rat (-453613116374999) 500000000000000,Coeff.rat (-182450695718749) 500000000000000]
  x1 := ![Coeff.rat (268020445675001) 500000000000000,Coeff.rat (478160574343751) 500000000000000,Coeff.rat (-190846687624999) 500000000000000,Coeff.rat (-433127703187499) 500000000000000]
  y1 := ![Coeff.rat (500000003777699) 1000000000000000,Coeff.rat (17010513928743) 250000000000000,Coeff.rat (-124999998111151) 250000000000000,Coeff.rat (1) 500000000000000]
  y3 := ![Coeff.rat (500000002686763) 1000000000000000,Coeff.rat (1) 500000000000000,Coeff.rat (-124999998656619) 250000000000000,Coeff.rat (17886267055581) 250000000000000]
  i1 := Coeff.rat (1045673835853543) 1000000000000000
  i3 := Coeff.rat (1102260895795291) 1000000000000000

def frame11_0 : Frame := ⟨Coeff.rat (5921141) 5000000,Coeff.rat (4078859) 5000000,![Coeff.rat (1711071) 5921141,Coeff.rat (-7544347) 5921141,Coeff.rat (3843409) 11842282,Coeff.rat (7201561) 5921141],![Coeff.rat (6329366) 4078859,Coeff.rat (350847) 8157718,Coeff.rat (-12749451) 8157718,Coeff.rat (-408251) 4078859]⟩

theorem frame11_0_axes : frame11_0.axes=axes11_0 := by
  norm_num [frame11_0,Frame.axes,axes11_0]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve11_0 : Curve where
  right := bySign
    ![![Coeff.rat (5760029) 2000000,Coeff.rat (14676597) 5000000,Coeff.rat (7625613) 2000000,Coeff.rat (4329083) 1250000,Coeff.rat (22356297) 10000000],![Coeff.rat (5332793) 2500000,Coeff.rat (8646701) 5000000,Coeff.rat (2345973) 1250000,Coeff.rat (62647) 1250000,Coeff.rat (5142589) 2000000],![Coeff.rat (249253) 200000,Coeff.rat (13775731) 10000000,Coeff.rat (29219) 500000,Coeff.rat (199637) 156250,Coeff.rat (3231221) 625000],![Coeff.rat (59294887) 5000000,Coeff.rat (119574449) 10000000,Coeff.rat (250559) 5000000,Coeff.rat (630817) 10000000,Coeff.rat (1369427) 10000000]]
    ![![Coeff.rat (14505153) 5000000,Coeff.rat (12428657) 5000000,Coeff.rat (15731081) 5000000,Coeff.rat (602673) 10000000,Coeff.rat (105461) 1000000],![Coeff.rat (5057591) 2500000,Coeff.rat (1064251) 500000,Coeff.rat (17671279) 5000000,Coeff.rat (726389) 10000000,Coeff.rat (41973) 400000],![Coeff.rat (6763399) 5000000,Coeff.rat (7515523) 10000000,Coeff.rat (15702897) 10000000,Coeff.rat (14608419) 10000000,Coeff.rat (4884861) 10000000],![Coeff.rat (117191877) 10000000,Coeff.rat (29784007) 2500000,Coeff.rat (2521) 15625,Coeff.rat (160933) 500000,Coeff.rat (2375919) 10000000]]
  left := bySign
    ![![Coeff.rat (3786519) 5000000,Coeff.rat (305957) 312500,Coeff.rat (303327) 5000000,Coeff.rat (14785217) 5000000,Coeff.rat (277921) 2500000],![Coeff.rat (10701259) 5000000,Coeff.rat (4477581) 2000000,Coeff.rat (7820929) 2500000,Coeff.rat (10023) 200000,Coeff.rat (6427) 25000],![Coeff.rat (13869759) 5000000,Coeff.rat (25424731) 10000000,Coeff.rat (2752129) 1000000,Coeff.rat (125483) 2500000,Coeff.rat (501821) 10000000],![Coeff.rat (85359147) 10000000,Coeff.rat (11895743) 1000000,Coeff.rat (25434369) 2500000,Coeff.rat (1694511) 10000000,Coeff.rat (4596823) 10000000]]
    ![![Coeff.rat (3722531) 5000000,Coeff.rat (2293909) 2500000,Coeff.rat (606361) 10000000,Coeff.rat (1601997) 1250000,Coeff.rat (536583) 200000],![Coeff.rat (4244107) 2000000,Coeff.rat (24954499) 10000000,Coeff.rat (502087) 10000000,Coeff.rat (3299287) 5000000,Coeff.rat (24041517) 5000000],![Coeff.rat (1671163) 625000,Coeff.rat (27247993) 10000000,Coeff.rat (23070923) 5000000,Coeff.rat (501201) 10000000,Coeff.rat (912919) 500000],![Coeff.rat (16288217) 2000000,Coeff.rat (119049101) 10000000,Coeff.rat (500953) 10000000,Coeff.rat (133381) 2500000,Coeff.rat (2444301) 10000000]]
  B := bySign
    ![![0,Coeff.rat (11) 250000,Coeff.rat (17) 312500,Coeff.rat (703) 10000000,Coeff.rat (10633) 2500000],![0,Coeff.rat (138667) 10000000,Coeff.rat (1307) 10000000,Coeff.rat (297) 5000000,Coeff.rat (10739) 10000000],![0,Coeff.rat (13331) 5000000,Coeff.rat (129) 1250000,Coeff.rat (43) 500000,Coeff.rat (10813) 10000000],![0,Coeff.rat (303789) 1250000,Coeff.rat (5037) 10000000,Coeff.rat (24837) 5000000,Coeff.rat (10657) 10000000]]
    ![![0,Coeff.rat (45679) 10000000,Coeff.rat (523) 5000000,Coeff.rat (4369) 10000000,Coeff.rat (17061) 5000000],![0,Coeff.rat (10489) 10000000,Coeff.rat (69) 500000,Coeff.rat (1599) 2000000,Coeff.rat (29377) 10000000],![0,Coeff.rat (501) 10000000,Coeff.rat (547) 10000000,Coeff.rat (653) 10000000,Coeff.rat (10663) 2000000],![0,Coeff.rat (18261) 5000000,Coeff.rat (14793) 5000000,Coeff.rat (14861) 2500000,Coeff.rat (1279) 1250000]]
  E := bySign
    ![![Coeff.rat (54437) 2000000,Coeff.rat (125047) 2500000,Coeff.rat (37723) 2000000,Coeff.rat (415707) 5000000,Coeff.rat (2209979) 10000000],![Coeff.rat (332231) 10000000,Coeff.rat (71541) 2000000,Coeff.rat (34087) 1000000,Coeff.rat (77743) 2500000,Coeff.rat (13221) 250000],![Coeff.rat (13309) 2500000,Coeff.rat (28253) 10000000,Coeff.rat (6991) 5000000,Coeff.rat (692107) 10000000,Coeff.rat (6524559) 5000000],![Coeff.rat (288577) 10000000,Coeff.rat (56017) 2500000,Coeff.rat (1491) 40000,Coeff.rat (1905141) 10000000,Coeff.rat (358881) 2000000]]
    ![![Coeff.rat (124639) 5000000,Coeff.rat (81307) 2500000,Coeff.rat (473) 10000000,Coeff.rat (539213) 10000000,Coeff.rat (1341207) 10000000],![Coeff.rat (335629) 10000000,Coeff.rat (332053) 10000000,Coeff.rat (475477) 10000000,Coeff.rat (4861) 2500000,Coeff.rat (1456973) 10000000],![Coeff.rat (1301) 5000000,Coeff.rat (76539) 10000000,Coeff.rat (100921) 2500000,Coeff.rat (319789) 10000000,Coeff.rat (12519) 500000],![Coeff.rat (323731) 10000000,Coeff.rat (103043) 5000000,Coeff.rat (102347) 5000000,Coeff.rat (1204113) 10000000,Coeff.rat (824711) 2500000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (387) 5000000,Coeff.rat (3) 31250],![Coeff.rat (617) 10000000,Coeff.rat (43) 400000],![Coeff.rat (207) 2000000,Coeff.rat (1799) 10000000],![Coeff.rat (81) 1250000,Coeff.rat (617) 5000000]]
    ![![Coeff.rat (67) 1250000,Coeff.rat (1523) 10000000],![Coeff.rat (59) 1000000,Coeff.rat (509) 5000000],![Coeff.rat (53) 500000,Coeff.rat (1197) 10000000],![Coeff.rat (79) 2000000,Coeff.rat (351) 5000000]]
  eta1 := bySign
    ![![Coeff.rat (6071107) 10000000,Coeff.rat (11981) 10000000],![Coeff.rat (66292029) 10000000,Coeff.rat (72917607) 10000000],![Coeff.rat (2537) 1250000,Coeff.rat (1769) 10000000],![Coeff.rat (323) 5000000,Coeff.rat (69) 625000]]
    ![![Coeff.rat (13827207) 10000000,Coeff.rat (757) 5000000],![Coeff.rat (14075683) 2000000,Coeff.rat (11249697) 1250000],![Coeff.rat (3559811) 5000000,Coeff.rat (4138721) 2500000],![Coeff.rat (397) 10000000,Coeff.rat (703) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (14893413) 500000
  delta := Coeff.rat (678937) 5000000
  scale := Coeff.rat (18510899) 10000000

def model11_0 := packModel frame11_0 schur11_0 curve11_0 bounds11

theorem squares11_0 : model11_0.Squares :=
  pack_squares good11_0 frame11_0_axes

def frame11_1 : Frame := ⟨Coeff.rat (10099169) 10000000,Coeff.rat (9900831) 10000000,![Coeff.rat (2535721) 10099169,Coeff.rat (-14102519) 10099169,Coeff.rat (3954217) 10099169,Coeff.rat (13618913) 10099169],![Coeff.rat (14045465) 9900831,Coeff.rat (-2584360) 9900831,Coeff.rat (-12564463) 9900831,Coeff.rat (-3373868) 9900831]⟩

theorem frame11_1_axes : frame11_1.axes=axes11_1 := by
  norm_num [frame11_1,Frame.axes,axes11_1]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve11_1 : Curve where
  right := bySign
    ![![Coeff.rat (574781) 250000,Coeff.rat (22137597) 10000000,Coeff.rat (21360319) 10000000,Coeff.rat (250987) 5000000,Coeff.rat (20791059) 10000000],![Coeff.rat (2900911) 2000000,Coeff.rat (1097831) 2000000,Coeff.rat (918689) 500000,Coeff.rat (133331) 2500000,Coeff.rat (39893) 20000],![Coeff.rat (2682307) 625000,Coeff.rat (28157923) 10000000,Coeff.rat (254121) 5000000,Coeff.rat (10041) 200000,Coeff.rat (6035793) 10000000],![Coeff.rat (8420839) 1250000,Coeff.rat (98017877) 10000000,Coeff.rat (31323) 625000,Coeff.rat (284503) 5000000,Coeff.rat (312889) 500000]]
    ![![Coeff.rat (2277171) 1000000,Coeff.rat (20051179) 10000000,Coeff.rat (28000487) 10000000,Coeff.rat (25149) 500000,Coeff.rat (250921) 5000000],![Coeff.rat (3391359) 2500000,Coeff.rat (4974247) 2500000,Coeff.rat (22583003) 10000000,Coeff.rat (96363) 1250000,Coeff.rat (1528959) 10000000],![Coeff.rat (14167273) 5000000,Coeff.rat (3972197) 2500000,Coeff.rat (809337) 156250,Coeff.rat (1397469) 10000000,Coeff.rat (266487) 1250000],![Coeff.rat (12600769) 2000000,Coeff.rat (6335337) 2000000,Coeff.rat (532133) 10000000,Coeff.rat (642883) 2000000,Coeff.rat (138167) 500000]]
  left := bySign
    ![![Coeff.rat (579983) 500000,Coeff.rat (4608701) 2500000,Coeff.rat (7252207) 5000000,Coeff.rat (638927) 10000000,Coeff.rat (10509) 100000],![Coeff.rat (12000283) 5000000,Coeff.rat (73669) 31250,Coeff.rat (13880343) 5000000,Coeff.rat (502847) 10000000,Coeff.rat (2459389) 10000000],![Coeff.rat (1893827) 400000,Coeff.rat (7307529) 2000000,Coeff.rat (251087) 5000000,Coeff.rat (250921) 5000000,Coeff.rat (3892477) 10000000],![Coeff.rat (39741899) 10000000,Coeff.rat (17181533) 2500000,Coeff.rat (10571433) 5000000,Coeff.rat (3808663) 10000000,Coeff.rat (1118947) 2500000]]
    ![![Coeff.rat (347769) 312500,Coeff.rat (461253) 625000,Coeff.rat (11014059) 10000000,Coeff.rat (531161) 10000000,Coeff.rat (22321281) 10000000],![Coeff.rat (5788857) 2500000,Coeff.rat (4675873) 2000000,Coeff.rat (10603349) 5000000,Coeff.rat (63381) 1250000,Coeff.rat (1031017) 500000],![Coeff.rat (46516709) 10000000,Coeff.rat (85661021) 10000000,Coeff.rat (501097) 10000000,Coeff.rat (20073) 400000,Coeff.rat (2875729) 2000000],![Coeff.rat (1641193) 625000,Coeff.rat (5165393) 1250000,Coeff.rat (63529) 1250000,Coeff.rat (15689) 312500,Coeff.rat (2237167) 10000000]]
  B := bySign
    ![![0,Coeff.rat (467) 2500000,Coeff.rat (589) 5000000,Coeff.rat (33) 62500,Coeff.rat (4321) 1250000],![0,Coeff.rat (10579) 2000000,Coeff.rat (859) 2500000,Coeff.rat (27) 312500,Coeff.rat (1081) 1000000],![0,Coeff.rat (813) 10000000,Coeff.rat (101) 1250000,Coeff.rat (161) 2000000,Coeff.rat (26799) 2500000],![0,Coeff.rat (3428043) 5000000,Coeff.rat (12583) 5000000,Coeff.rat (8813) 1000000,Coeff.rat (10183) 10000000]]
    ![![0,Coeff.rat (5863) 5000000,Coeff.rat (1193) 10000000,Coeff.rat (221) 2500000,Coeff.rat (10817) 10000000],![0,Coeff.rat (2123) 400000,Coeff.rat (3373) 2500000,Coeff.rat (11977) 10000000,Coeff.rat (649) 125000],![0,Coeff.rat (259) 5000000,Coeff.rat (2031) 10000000,Coeff.rat (3749) 2500000,Coeff.rat (2413) 312500],![0,Coeff.rat (429) 5000000,Coeff.rat (51) 625000,Coeff.rat (403) 5000000,Coeff.rat (81019) 10000000]]
  E := bySign
    ![![Coeff.rat (244397) 10000000,Coeff.rat (11309) 2500000,Coeff.rat (1196949) 10000000,Coeff.rat (101691) 10000000,Coeff.rat (19973) 625000],![Coeff.rat (279131) 10000000,Coeff.rat (57253) 2000000,Coeff.rat (419801) 10000000,Coeff.rat (409) 5000000,Coeff.rat (21473) 250000],![Coeff.rat (9119) 5000000,Coeff.rat (320621) 2000000,Coeff.rat (8812167) 10000000,Coeff.rat (6327393) 10000000,Coeff.rat (303243) 5000000],![Coeff.rat (329387) 10000000,Coeff.rat (269131) 10000000,Coeff.rat (1989171) 10000000,Coeff.rat (4565131) 10000000,Coeff.rat (1546701) 10000000]]
    ![![Coeff.rat (12091) 500000,Coeff.rat (355363) 10000000,Coeff.rat (42047) 10000000,Coeff.rat (1659) 5000000,Coeff.rat (607433) 2000000],![Coeff.rat (100917) 2500000,Coeff.rat (19847) 2000000,Coeff.rat (176341) 2500000,Coeff.rat (28619) 2000000,Coeff.rat (134009) 2500000],![Coeff.rat (129) 200000,Coeff.rat (740513) 10000000,Coeff.rat (16131) 200000,Coeff.rat (449237) 5000000,Coeff.rat (3730231) 10000000],![Coeff.rat (186819) 5000000,Coeff.rat (1654073) 2500000,Coeff.rat (12870067) 10000000,Coeff.rat (5352881) 10000000,Coeff.rat (70123) 1000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (2541) 2000000,Coeff.rat (2323) 10000000],![Coeff.rat (13266677) 10000000,Coeff.rat (357) 2000000],![Coeff.rat (313) 2000000,Coeff.rat (1359) 10000000],![Coeff.rat (7) 125000,Coeff.rat (87) 1250000]]
    ![![Coeff.rat (469) 10000000,Coeff.rat (1323) 10000000],![Coeff.rat (641) 400000,Coeff.rat (2929) 2000000],![Coeff.rat (477) 5000000,Coeff.rat (1149) 10000000],![Coeff.rat (17) 100000,Coeff.rat (817) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (16143) 10000000,Coeff.rat (607) 2000000],![Coeff.rat (5944949) 2000000,Coeff.rat (9209441) 2000000],![Coeff.rat (299) 2000000,Coeff.rat (167) 1250000],![Coeff.rat (679) 10000000,Coeff.rat (707) 10000000]]
    ![![Coeff.rat (1208487) 400000,Coeff.rat (12370489) 5000000],![Coeff.rat (13007) 10000000,Coeff.rat (867) 1250000],![Coeff.rat (1060797) 1000000,Coeff.rat (41763) 10000000],![Coeff.rat (1751) 10000000,Coeff.rat (817) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (70611783) 2500000
  delta := Coeff.rat (137981) 2000000
  scale := Coeff.rat (8454569) 5000000

def model11_1 := packModel frame11_1 schur11_1 curve11_1 bounds11

theorem squares11_1 : model11_1.Squares :=
  pack_squares good11_1 frame11_1_axes

def frame11_2 : Frame := ⟨Coeff.rat (9942221) 10000000,Coeff.rat (10057779) 10000000,![Coeff.rat (2276675) 9942221,Coeff.rat (-13878440) 9942221,Coeff.rat (2318359) 9942221,Coeff.rat (14404732) 9942221],![Coeff.rat (14255596) 10057779,Coeff.rat (-2528270) 10057779,Coeff.rat (-12221336) 10057779,Coeff.rat (-3043516) 10057779]⟩

theorem frame11_2_axes : frame11_2.axes=axes11_2 := by
  norm_num [frame11_2,Frame.axes,axes11_2]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve11_2 : Curve where
  right := bySign
    ![![Coeff.rat (21012883) 10000000,Coeff.rat (10559777) 5000000,Coeff.rat (161257) 78125,Coeff.rat (63187) 1250000,Coeff.rat (19204467) 10000000],![Coeff.rat (2237889) 2000000,Coeff.rat (9578543) 10000000,Coeff.rat (2798759) 10000000,Coeff.rat (15492959) 10000000,Coeff.rat (12677943) 5000000],![Coeff.rat (30731317) 5000000,Coeff.rat (19238039) 10000000,Coeff.rat (338193) 5000000,Coeff.rat (191229) 2500000,Coeff.rat (33903) 200000],![Coeff.rat (8763007) 2000000,Coeff.rat (78292239) 10000000,Coeff.rat (41786779) 10000000,Coeff.rat (598563) 10000000,Coeff.rat (11893493) 10000000]]
    ![![Coeff.rat (20153163) 10000000,Coeff.rat (22668463) 10000000,Coeff.rat (26508301) 10000000,Coeff.rat (501471) 10000000,Coeff.rat (250879) 5000000],![Coeff.rat (7013957) 5000000,Coeff.rat (14476139) 5000000,Coeff.rat (4606521) 10000000,Coeff.rat (6954697) 10000000,Coeff.rat (540987) 5000000],![Coeff.rat (4410007) 1000000,Coeff.rat (36166121) 10000000,Coeff.rat (24332811) 5000000,Coeff.rat (123671) 1250000,Coeff.rat (1257663) 5000000],![Coeff.rat (23421973) 5000000,Coeff.rat (7130333) 1250000,Coeff.rat (321949) 5000000,Coeff.rat (1333213) 10000000,Coeff.rat (1573039) 5000000]]
  left := bySign
    ![![Coeff.rat (16681481) 10000000,Coeff.rat (14773329) 10000000,Coeff.rat (28008971) 10000000,Coeff.rat (404209) 5000000,Coeff.rat (188491) 1000000],![Coeff.rat (6779979) 2500000,Coeff.rat (2837501) 1250000,Coeff.rat (29402353) 10000000,Coeff.rat (25207) 500000,Coeff.rat (1565993) 10000000],![Coeff.rat (49517503) 10000000,Coeff.rat (28369389) 10000000,Coeff.rat (714233) 10000000,Coeff.rat (947777) 10000000,Coeff.rat (3432047) 10000000],![Coeff.rat (11715451) 5000000,Coeff.rat (662723) 250000,Coeff.rat (1796361) 400000,Coeff.rat (1231723) 2500000,Coeff.rat (254043) 625000]]
    ![![Coeff.rat (8907507) 5000000,Coeff.rat (10108667) 10000000,Coeff.rat (400381) 312500,Coeff.rat (51611) 1000000,Coeff.rat (11596087) 5000000],![Coeff.rat (26033909) 10000000,Coeff.rat (1066027) 400000,Coeff.rat (16671511) 10000000,Coeff.rat (125377) 2500000,Coeff.rat (169793) 80000],![Coeff.rat (62135507) 10000000,Coeff.rat (13027953) 1250000,Coeff.rat (500841) 10000000,Coeff.rat (507417) 10000000,Coeff.rat (539937) 10000000],![Coeff.rat (16736523) 10000000,Coeff.rat (18355023) 5000000,Coeff.rat (563013) 10000000,Coeff.rat (520667) 10000000,Coeff.rat (7179997) 10000000]]
  B := bySign
    ![![0,Coeff.rat (233) 2500000,Coeff.rat (1407) 5000000,Coeff.rat (16329) 10000000,Coeff.rat (70569) 10000000],![0,Coeff.rat (43633) 10000000,Coeff.rat (837) 10000000,Coeff.rat (81) 1000000,Coeff.rat (1351) 1250000],![0,Coeff.rat (873) 10000000,Coeff.rat (6673) 10000000,Coeff.rat (3799) 2500000,Coeff.rat (23547) 10000000],![0,Coeff.rat (211) 5000000,Coeff.rat (21699) 10000000,Coeff.rat (32709) 2500000,Coeff.rat (5059) 5000000]]
    ![![0,Coeff.rat (4147) 2000000,Coeff.rat (819) 10000000,Coeff.rat (851) 10000000,Coeff.rat (10817) 10000000],![0,Coeff.rat (4871) 10000000,Coeff.rat (29) 312500,Coeff.rat (41) 500000,Coeff.rat (41119) 10000000],![0,Coeff.rat (409) 10000000,Coeff.rat (1319) 10000000,Coeff.rat (12901) 10000000,Coeff.rat (101587) 10000000],![0,Coeff.rat (797) 10000000,Coeff.rat (2489) 5000000,Coeff.rat (27897) 10000000,Coeff.rat (409) 400000]]
  E := bySign
    ![![Coeff.rat (111969) 5000000,Coeff.rat (74367) 2500000,Coeff.rat (526781) 10000000,Coeff.rat (72739) 10000000,Coeff.rat (97081) 2500000],![Coeff.rat (274323) 10000000,Coeff.rat (460067) 10000000,Coeff.rat (609) 10000000,Coeff.rat (207) 5000000,Coeff.rat (2259337) 5000000],![Coeff.rat (2607) 10000000,Coeff.rat (7681263) 10000000,Coeff.rat (2151) 2500,Coeff.rat (3963417) 10000000,Coeff.rat (2428) 15625],![Coeff.rat (181) 5000,Coeff.rat (98919) 5000000,Coeff.rat (1233231) 10000000,Coeff.rat (860017) 10000000,Coeff.rat (61409) 500000]]
    ![![Coeff.rat (233041) 10000000,Coeff.rat (250397) 10000000,Coeff.rat (5229) 312500,Coeff.rat (202817) 10000000,Coeff.rat (2665591) 10000000],![Coeff.rat (336637) 10000000,Coeff.rat (237) 10000000,Coeff.rat (462981) 2000000,Coeff.rat (1431) 10000000,Coeff.rat (600061) 10000000],![Coeff.rat (537) 312500,Coeff.rat (158631) 2500000,Coeff.rat (757897) 10000000,Coeff.rat (2401773) 5000000,Coeff.rat (2646973) 10000000],![Coeff.rat (51797) 1250000,Coeff.rat (3947) 2000000,Coeff.rat (7168717) 10000000,Coeff.rat (1813983) 2500000,Coeff.rat (35109) 625000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (2061) 5000000,Coeff.rat (601) 2500000],![Coeff.rat (101) 5000000,Coeff.rat (339) 2000000],![Coeff.rat (293) 5000000,Coeff.rat (597) 5000000],![Coeff.rat (14689) 10000000,Coeff.rat (26881) 5000000]]
    ![![Coeff.rat (239) 5000000,Coeff.rat (257) 2500000],![Coeff.rat (2523) 2500000,Coeff.rat (2259) 10000000],![Coeff.rat (83) 5000000,Coeff.rat (697) 10000000],![Coeff.rat (1467) 10000000,Coeff.rat (21) 250000]]
  eta1 := bySign
    ![![Coeff.rat (8601) 10000000,Coeff.rat (4243) 10000000],![Coeff.rat (45472377) 10000000,Coeff.rat (6824467) 2500000],![Coeff.rat (117) 2000000,Coeff.rat (1193) 10000000],![Coeff.rat (869) 2000000,Coeff.rat (749) 312500]]
    ![![Coeff.rat (20746163) 10000000,Coeff.rat (31610713) 10000000],![Coeff.rat (1387) 1250000,Coeff.rat (2183) 10000000],![Coeff.rat (83) 5000000,Coeff.rat (349) 5000000],![Coeff.rat (143) 625000,Coeff.rat (841) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (69957727) 2500000
  delta := Coeff.rat (45539) 10000000
  scale := Coeff.rat (15792211) 10000000

def model11_2 := packModel frame11_2 schur11_2 curve11_2 bounds11

theorem squares11_2 : model11_2.Squares :=
  pack_squares good11_2 frame11_2_axes

def frame11_3 : Frame := ⟨Coeff.rat (11099281) 10000000,Coeff.rat (8900719) 10000000,![Coeff.rat (1744662) 11099281,Coeff.rat (-13976482) 11099281,Coeff.rat (2152739) 11099281,Coeff.rat (18549870) 11099281],![Coeff.rat (13643178) 8900719,Coeff.rat (444601) 8900719,Coeff.rat (-14036994) 8900719,Coeff.rat (-31246) 8900719]⟩

theorem frame11_3_axes : frame11_3.axes=axes11_3 := by
  norm_num [frame11_3,Frame.axes,axes11_3]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve11_3 : Curve where
  right := bySign
    ![![Coeff.rat (11750369) 5000000,Coeff.rat (1032671) 400000,Coeff.rat (571112) 78125,Coeff.rat (9041001) 5000000,Coeff.rat (4389339) 2500000],![Coeff.rat (15253071) 5000000,Coeff.rat (35205891) 10000000,Coeff.rat (1732663) 2000000,Coeff.rat (501577) 10000000,Coeff.rat (36351901) 10000000],![Coeff.rat (2086703) 500000,Coeff.rat (26954837) 10000000,Coeff.rat (362371) 5000000,Coeff.rat (11255469) 2000000,Coeff.rat (25521743) 5000000],![Coeff.rat (16114531) 5000000,Coeff.rat (570539) 625000,Coeff.rat (37977039) 5000000,Coeff.rat (65951) 1000000,Coeff.rat (5113397) 10000000]]
    ![![Coeff.rat (21296569) 10000000,Coeff.rat (7404767) 5000000,Coeff.rat (22194373) 5000000,Coeff.rat (1178967) 10000000,Coeff.rat (122973) 500000],![Coeff.rat (511507) 156250,Coeff.rat (11644017) 5000000,Coeff.rat (29361761) 10000000,Coeff.rat (250901) 5000000,Coeff.rat (5511627) 10000000],![Coeff.rat (9548281) 2500000,Coeff.rat (20504423) 5000000,Coeff.rat (7528143) 10000000,Coeff.rat (3646097) 1000000,Coeff.rat (5598909) 10000000],![Coeff.rat (29922107) 10000000,Coeff.rat (3578471) 1000000,Coeff.rat (119969859) 10000000,Coeff.rat (14526023) 5000000,Coeff.rat (138013) 312500]]
  left := bySign
    ![![Coeff.rat (9693959) 2500000,Coeff.rat (3476739) 1250000,Coeff.rat (524801) 1000000,Coeff.rat (22653969) 5000000,Coeff.rat (1621721) 5000000],![Coeff.rat (17623653) 5000000,Coeff.rat (8253309) 2500000,Coeff.rat (34899529) 10000000,Coeff.rat (31553) 625000,Coeff.rat (358711) 1250000],![Coeff.rat (9901627) 5000000,Coeff.rat (3955889) 1000000,Coeff.rat (66899) 50000,Coeff.rat (250851) 5000000,Coeff.rat (4503731) 10000000],![Coeff.rat (34062457) 10000000,Coeff.rat (18042947) 10000000,Coeff.rat (119998993) 10000000,Coeff.rat (1431361) 625000,Coeff.rat (4337307) 10000000]]
    ![![Coeff.rat (18770681) 5000000,Coeff.rat (53010443) 10000000,Coeff.rat (2487999) 10000000,Coeff.rat (504933) 2500000,Coeff.rat (22667609) 10000000],![Coeff.rat (29734331) 10000000,Coeff.rat (20144603) 10000000,Coeff.rat (2219523) 2000000,Coeff.rat (501891) 10000000,Coeff.rat (8863223) 2500000],![Coeff.rat (22064647) 10000000,Coeff.rat (3295863) 2500000,Coeff.rat (43186869) 10000000,Coeff.rat (745213) 1000000,Coeff.rat (61486157) 10000000],![Coeff.rat (7262913) 2500000,Coeff.rat (8773741) 2500000,Coeff.rat (36116591) 5000000,Coeff.rat (2715779) 5000000,Coeff.rat (866203) 2500000]]
  B := bySign
    ![![0,Coeff.rat (101) 2500000,Coeff.rat (19) 500000,Coeff.rat (257) 10000000,Coeff.rat (10179) 10000000],![0,Coeff.rat (7413) 2000000,Coeff.rat (579) 10000000,Coeff.rat (371) 5000000,Coeff.rat (10803) 10000000],![0,Coeff.rat (8821) 2500000,Coeff.rat (457) 5000000,Coeff.rat (51) 625000,Coeff.rat (761) 500000],![0,Coeff.rat (338063) 5000000,Coeff.rat (931) 5000000,Coeff.rat (521) 5000000,Coeff.rat (10173) 10000000]]
    ![![0,Coeff.rat (13971) 5000000,Coeff.rat (1101) 625000,Coeff.rat (19431) 5000000,Coeff.rat (87697) 10000000],![0,Coeff.rat (1841) 2000000,Coeff.rat (807) 10000000,Coeff.rat (161) 2000000,Coeff.rat (5403) 5000000],![0,Coeff.rat (37353) 5000000,Coeff.rat (137) 2500000,Coeff.rat (931) 10000000,Coeff.rat (10867) 10000000],![0,Coeff.rat (206203) 10000000,Coeff.rat (133) 2500000,Coeff.rat (6887) 10000000,Coeff.rat (10159) 10000000]]
  E := bySign
    ![![Coeff.rat (38741) 10000000,Coeff.rat (2451) 78125,Coeff.rat (223173) 10000000,Coeff.rat (771) 5000000,Coeff.rat (500911) 5000000],![Coeff.rat (112537) 10000000,Coeff.rat (234487) 10000000,Coeff.rat (69629) 10000000,Coeff.rat (1527279) 5000000,Coeff.rat (2107881) 5000000],![Coeff.rat (109621) 10000000,Coeff.rat (17) 1000000,Coeff.rat (705979) 2000000,Coeff.rat (2118047) 10000000,Coeff.rat (190917) 5000000],![Coeff.rat (71953) 5000000,Coeff.rat (299553) 10000000,Coeff.rat (288443) 10000000,Coeff.rat (1828053) 5000000,Coeff.rat (23479) 125000]]
    ![![Coeff.rat (19311) 5000000,Coeff.rat (26497) 2500000,Coeff.rat (356113) 10000000,Coeff.rat (72807) 2000000,Coeff.rat (227719) 2500000],![Coeff.rat (3487) 312500,Coeff.rat (163139) 10000000,Coeff.rat (72983) 5000000,Coeff.rat (144383) 10000000,Coeff.rat (31253) 1000000],![Coeff.rat (87441) 10000000,Coeff.rat (293663) 10000000,Coeff.rat (118879) 2000000,Coeff.rat (71389) 2500000,Coeff.rat (103453) 2000000],![Coeff.rat (162027) 10000000,Coeff.rat (191983) 10000000,Coeff.rat (183637) 5000000,Coeff.rat (124161) 2000000,Coeff.rat (1506697) 10000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (7) 312500,Coeff.rat (451) 10000000],![Coeff.rat (113) 1000000,Coeff.rat (29) 250000],![Coeff.rat (77) 1000000,Coeff.rat (1291) 10000000],![Coeff.rat (1027) 10000000,Coeff.rat (881) 10000000]]
    ![![Coeff.rat (207) 5000000,Coeff.rat (547) 5000000],![Coeff.rat (667) 10000000,Coeff.rat (353) 2000000],![Coeff.rat (57) 2000000,Coeff.rat (159) 2000000],![Coeff.rat (63) 1250000,Coeff.rat (723) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (9) 400000,Coeff.rat (113) 2500000],![Coeff.rat (5412837) 2000000,Coeff.rat (24397203) 5000000],![Coeff.rat (6) 78125,Coeff.rat (161) 1250000],![Coeff.rat (16161) 5000000,Coeff.rat (889) 10000000]]
    ![![Coeff.rat (229) 5000000,Coeff.rat (12360713) 5000000],![Coeff.rat (32699749) 10000000,Coeff.rat (1102949) 156250],![Coeff.rat (7) 250000,Coeff.rat (397) 5000000],![Coeff.rat (63) 1000000,Coeff.rat (387) 5000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (63223869) 5000000
  delta := Coeff.rat (18964833) 10000000
  scale := Coeff.rat (8787753) 10000000

def model11_3 := packModel frame11_3 schur11_3 curve11_3 bounds11

theorem squares11_3 : model11_3.Squares :=
  pack_squares good11_3 frame11_3_axes

def models11 : Fin 4 → Model := ![model11_0,model11_1,model11_2,model11_3]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.squares11_0
#print axioms KuramotoCore.Round12.SmallArc.squares11_1
#print axioms KuramotoCore.Round12.SmallArc.squares11_2
#print axioms KuramotoCore.Round12.SmallArc.squares11_3
