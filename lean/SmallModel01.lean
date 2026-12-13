import SmallModelPack
import SmallSchur01

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open SmallSign

def bounds01 : Bounds where
  x0 := ![Coeff.rat (600660573750001) 500000000000000,Coeff.rat (250830286875001) 500000000000000,Coeff.rat (-454660572499999) 500000000000000,Coeff.rat (-156830285624999) 500000000000000]
  x1 := ![Coeff.rat (300330286875001) 500000000000000,Coeff.rat (456321147500001) 500000000000000,Coeff.rat (-180330285624999) 500000000000000,Coeff.rat (-355660572499999) 500000000000000]
  y1 := ![Coeff.rat (100000000249173) 200000000000000,Coeff.rat (93688848250081) 1000000000000000,Coeff.rat (-499999997508273) 1000000000000000,Coeff.rat (1) 500000000000000]
  y3 := ![Coeff.rat (250000000687327) 500000000000000,Coeff.rat (1) 500000000000000,Coeff.rat (-249999998625347) 500000000000000,Coeff.rat (93688848250081) 1000000000000000]
  i1 := Coeff.rat (500000000000001) 500000000000000
  i3 := Coeff.rat (21994429701731) 20000000000000

def frame01_0 : Frame := ⟨Coeff.rat (6302061) 5000000,Coeff.rat (3697939) 5000000,![Coeff.rat (2545601) 12604122,Coeff.rat (-16974767) 12604122,Coeff.rat (3249793) 12604122,Coeff.rat (1424468) 2100687],![Coeff.rat (5334772) 3697939,Coeff.rat (-1308697) 7395878,Coeff.rat (-12648115) 7395878,Coeff.rat (-194235) 3697939]⟩

theorem frame01_0_axes : frame01_0.axes=axes01_0 := by
  norm_num [frame01_0,Frame.axes,axes01_0]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve01_0 : Curve where
  right := bySign
    ![![Coeff.rat (2316489) 1000000,Coeff.rat (10329807) 5000000,Coeff.rat (8545461) 2500000,Coeff.rat (31477) 625000,Coeff.rat (16223661) 10000000],![Coeff.rat (193909) 62500,Coeff.rat (8893889) 2000000,Coeff.rat (18451839) 5000000,Coeff.rat (41209) 40000,Coeff.rat (29182109) 10000000],![Coeff.rat (8062099) 10000000,Coeff.rat (62933) 1250000,Coeff.rat (4271763) 2500000,Coeff.rat (251669) 5000000,Coeff.rat (4061453) 5000000],![Coeff.rat (55130299) 10000000,Coeff.rat (97603467) 10000000,Coeff.rat (62859) 1250000,Coeff.rat (6289) 125000,Coeff.rat (9165687) 5000000]]
    ![![Coeff.rat (26534649) 10000000,Coeff.rat (2773881) 1000000,Coeff.rat (3852811) 2000000,Coeff.rat (638597) 312500,Coeff.rat (21379) 80000],![Coeff.rat (28588563) 10000000,Coeff.rat (15012891) 5000000,Coeff.rat (11273317) 2500000,Coeff.rat (321909) 5000000,Coeff.rat (535839) 2000000],![Coeff.rat (3267317) 2000000,Coeff.rat (3514461) 1000000,Coeff.rat (513201) 250000,Coeff.rat (1046839) 10000000,Coeff.rat (810279) 5000000],![Coeff.rat (42561981) 10000000,Coeff.rat (29480859) 5000000,Coeff.rat (251677) 5000000,Coeff.rat (1117149) 2500000,Coeff.rat (726917) 5000000]]
  left := bySign
    ![![Coeff.rat (10793593) 10000000,Coeff.rat (2293117) 2500000,Coeff.rat (6649687) 5000000,Coeff.rat (37333) 625000,Coeff.rat (587811) 5000000],![Coeff.rat (3209061) 1250000,Coeff.rat (5781561) 5000000,Coeff.rat (44281951) 10000000,Coeff.rat (6773063) 5000000,Coeff.rat (368711) 5000000],![Coeff.rat (27206329) 10000000,Coeff.rat (24349037) 10000000,Coeff.rat (4105507) 1250000,Coeff.rat (503497) 10000000,Coeff.rat (188669) 400000],![Coeff.rat (4741629) 1250000,Coeff.rat (1174427) 2500000,Coeff.rat (60123813) 10000000,Coeff.rat (127571) 2500000,Coeff.rat (1438301) 5000000]]
    ![![Coeff.rat (550883) 625000,Coeff.rat (1103189) 2500000,Coeff.rat (9242919) 10000000,Coeff.rat (503331) 10000000,Coeff.rat (2360651) 2500000],![Coeff.rat (309013) 125000,Coeff.rat (24309037) 10000000,Coeff.rat (9665679) 5000000,Coeff.rat (4894809) 10000000,Coeff.rat (30120891) 10000000],![Coeff.rat (2489889) 1000000,Coeff.rat (14428643) 10000000,Coeff.rat (23369791) 10000000,Coeff.rat (503071) 10000000,Coeff.rat (20842869) 10000000],![Coeff.rat (118035667) 10000000,Coeff.rat (2835681) 2000000,Coeff.rat (251669) 5000000,Coeff.rat (251667) 5000000,Coeff.rat (2403707) 1250000]]
  B := bySign
    ![![0,Coeff.rat (3) 20000,Coeff.rat (1523) 10000000,Coeff.rat (4497) 10000000,Coeff.rat (5047) 1250000],![0,Coeff.rat (1611) 1000000,Coeff.rat (389) 2500000,Coeff.rat (301) 2000000,Coeff.rat (5641) 2500000],![0,Coeff.rat (1509) 10000000,Coeff.rat (751) 5000000,Coeff.rat (187) 1250000,Coeff.rat (7019) 2500000],![0,Coeff.rat (657) 5000000,Coeff.rat (57) 400000,Coeff.rat (1487) 10000000,Coeff.rat (10849) 10000000]]
    ![![0,Coeff.rat (329) 1250000,Coeff.rat (1519) 10000000,Coeff.rat (1499) 10000000,Coeff.rat (11501) 10000000],![0,Coeff.rat (2807) 5000000,Coeff.rat (351) 2000000,Coeff.rat (5681) 10000000,Coeff.rat (6413) 2500000],![0,Coeff.rat (129) 1000000,Coeff.rat (131) 1000000,Coeff.rat (17443) 10000000,Coeff.rat (11771) 2500000],![0,Coeff.rat (1491) 10000000,Coeff.rat (149) 1000000,Coeff.rat (149) 1000000,Coeff.rat (5449) 1250000]]
  E := bySign
    ![![Coeff.rat (6163) 1000000,Coeff.rat (5967) 10000000,Coeff.rat (2037) 10000000,Coeff.rat (1907677) 10000000,Coeff.rat (151163) 10000000],![Coeff.rat (46889) 5000000,Coeff.rat (151363) 10000000,Coeff.rat (297) 1250000,Coeff.rat (433) 5000000,Coeff.rat (3107) 10000],![Coeff.rat (211193) 10000000,Coeff.rat (17257) 10000000,Coeff.rat (154567) 1000000,Coeff.rat (615021) 2000000,Coeff.rat (559677) 10000000],![Coeff.rat (29541) 5000000,Coeff.rat (19083) 10000000,Coeff.rat (3953) 625000,Coeff.rat (28687) 50000,Coeff.rat (943423) 10000000]]
    ![![Coeff.rat (62661) 10000000,Coeff.rat (46007) 5000000,Coeff.rat (2) 15625,Coeff.rat (68269) 5000000,Coeff.rat (134039) 2500000],![Coeff.rat (4693) 500000,Coeff.rat (185017) 10000000,Coeff.rat (18347) 5000000,Coeff.rat (15531) 5000000,Coeff.rat (752063) 5000000],![Coeff.rat (140643) 10000000,Coeff.rat (250027) 10000000,Coeff.rat (221421) 10000000,Coeff.rat (393881) 2500000,Coeff.rat (295387) 1250000],![Coeff.rat (8933) 1250000,Coeff.rat (2171289) 5000000,Coeff.rat (361) 2500000,Coeff.rat (431367) 1250000,Coeff.rat (1503879) 10000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (823) 2500000,Coeff.rat (337) 1000000],![Coeff.rat (77) 1250000,Coeff.rat (953) 5000000],![Coeff.rat (1043) 5000000,Coeff.rat (2211) 10000000],![Coeff.rat (9901) 10000000,Coeff.rat (2813) 10000000]]
    ![![Coeff.rat (339) 2500000,Coeff.rat (1841) 10000000],![Coeff.rat (531) 10000000,Coeff.rat (1199) 2500000],![Coeff.rat (2821) 10000000,Coeff.rat (2851) 10000000],![Coeff.rat (3021) 10000000,Coeff.rat (51) 156250]]
  eta1 := bySign
    ![![Coeff.rat (5199309) 1000000,Coeff.rat (211) 625000],![Coeff.rat (22492533) 2500000,Coeff.rat (44997799) 5000000],![Coeff.rat (89995327) 10000000,Coeff.rat (17998923) 2000000],![Coeff.rat (4199) 5000000,Coeff.rat (172533) 10000000]]
    ![![Coeff.rat (17999127) 2000000,Coeff.rat (44997813) 5000000],![Coeff.rat (17997703) 2000000,Coeff.rat (16907587) 2000000],![Coeff.rat (246083) 62500,Coeff.rat (1363) 2500000],![Coeff.rat (579) 1000000,Coeff.rat (3289) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (87595171) 10000000
  delta := Coeff.rat (10287) 10000000
  scale := Coeff.rat (12030969) 10000000

def model01_0 := packModel frame01_0 schur01_0 curve01_0 bounds01

theorem squares01_0 : model01_0.Squares :=
  pack_squares good01_0 frame01_0_axes

def frame01_1 : Frame := ⟨Coeff.rat (6916781) 5000000,Coeff.rat (3083219) 5000000,![Coeff.rat (1878297) 6916781,Coeff.rat (-8409120) 6916781,Coeff.rat (2506745) 13833562,Coeff.rat (7457027) 6916781],![Coeff.rat (4661965) 3083219,Coeff.rat (128590) 3083219,Coeff.rat (-11863773) 6166438,Coeff.rat (-184156) 3083219]⟩

theorem frame01_1_axes : frame01_1.axes=axes01_1 := by
  norm_num [frame01_1,Frame.axes,axes01_1]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve01_1 : Curve where
  right := bySign
    ![![Coeff.rat (29546617) 10000000,Coeff.rat (36521321) 10000000,Coeff.rat (18381609) 10000000,Coeff.rat (504587) 10000000,Coeff.rat (20299) 312500],![Coeff.rat (21642697) 10000000,Coeff.rat (7613387) 5000000,Coeff.rat (8857957) 5000000,Coeff.rat (1337023) 2500000,Coeff.rat (319151) 100000],![Coeff.rat (918799) 1250000,Coeff.rat (11571843) 10000000,Coeff.rat (3200061) 2000000,Coeff.rat (503329) 10000000,Coeff.rat (504487) 10000000],![Coeff.rat (891287) 200000,Coeff.rat (28159133) 10000000,Coeff.rat (37616159) 10000000,Coeff.rat (273749) 2000000,Coeff.rat (7868533) 2500000]]
    ![![Coeff.rat (13523653) 5000000,Coeff.rat (18725253) 10000000,Coeff.rat (12142611) 5000000,Coeff.rat (25173) 500000,Coeff.rat (66577) 250000],![Coeff.rat (3262689) 1250000,Coeff.rat (17346343) 10000000,Coeff.rat (18670037) 10000000,Coeff.rat (100671) 2000000,Coeff.rat (97653) 400000],![Coeff.rat (7352921) 10000000,Coeff.rat (572733) 625000,Coeff.rat (3998429) 1250000,Coeff.rat (344283) 5000000,Coeff.rat (821783) 2500000],![Coeff.rat (10698389) 2500000,Coeff.rat (72482019) 10000000,Coeff.rat (502981) 10000000,Coeff.rat (15685943) 10000000,Coeff.rat (3737229) 10000000]]
  left := bySign
    ![![Coeff.rat (1789449) 1000000,Coeff.rat (11957537) 10000000,Coeff.rat (2509107) 1000000,Coeff.rat (41907) 625000,Coeff.rat (17591) 100000],![Coeff.rat (19039233) 10000000,Coeff.rat (6784091) 2500000,Coeff.rat (28523903) 10000000,Coeff.rat (350583) 5000000,Coeff.rat (2826033) 10000000],![Coeff.rat (3228263) 1250000,Coeff.rat (12937623) 2500000,Coeff.rat (503343) 10000000,Coeff.rat (4635911) 10000000,Coeff.rat (164493) 2000000],![Coeff.rat (119997163) 10000000,Coeff.rat (2894321) 2000000,Coeff.rat (30360829) 10000000,Coeff.rat (2855343) 10000000,Coeff.rat (970319) 2500000]]
    ![![Coeff.rat (3436927) 2000000,Coeff.rat (16112807) 5000000,Coeff.rat (1008189) 2500000,Coeff.rat (519067) 10000000,Coeff.rat (6667967) 10000000],![Coeff.rat (3484401) 2000000,Coeff.rat (3918733) 2000000,Coeff.rat (9795807) 10000000,Coeff.rat (251667) 5000000,Coeff.rat (30408323) 10000000],![Coeff.rat (15573921) 5000000,Coeff.rat (24816091) 5000000,Coeff.rat (502843) 10000000,Coeff.rat (251451) 5000000,Coeff.rat (2104937) 10000000],![Coeff.rat (119997733) 10000000,Coeff.rat (100983) 2000000,Coeff.rat (18659917) 5000000,Coeff.rat (9583219) 10000000,Coeff.rat (1262479) 400000]]
  B := bySign
    ![![0,Coeff.rat (1879) 5000000,Coeff.rat (1599) 10000000,Coeff.rat (1591) 2000000,Coeff.rat (13511) 2000000],![0,Coeff.rat (10601) 5000000,Coeff.rat (367) 2000000,Coeff.rat (139) 200000,Coeff.rat (25321) 10000000],![0,Coeff.rat (317) 312500,Coeff.rat (1493) 10000000,Coeff.rat (1493) 10000000,Coeff.rat (13529) 5000000],![0,Coeff.rat (21) 156250,Coeff.rat (327) 2500000,Coeff.rat (1293) 10000000,Coeff.rat (5481) 5000000]]
    ![![0,Coeff.rat (1527) 10000000,Coeff.rat (1523) 10000000,Coeff.rat (753) 5000000,Coeff.rat (5751) 5000000],![0,Coeff.rat (6757) 5000000,Coeff.rat (1501) 10000000,Coeff.rat (15247) 5000000,Coeff.rat (2993) 2500000],![0,Coeff.rat (17299) 10000000,Coeff.rat (261) 2000000,Coeff.rat (2197) 2500000,Coeff.rat (37359) 2500000],![0,Coeff.rat (81017) 10000000,Coeff.rat (293) 2000000,Coeff.rat (1489) 10000000,Coeff.rat (11029) 10000000]]
  E := bySign
    ![![Coeff.rat (157973) 5000000,Coeff.rat (60443) 5000000,Coeff.rat (248861) 625000,Coeff.rat (2192107) 5000000,Coeff.rat (1880357) 10000000],![Coeff.rat (2301) 1250000,Coeff.rat (2443) 10000000,Coeff.rat (3469) 10000000,Coeff.rat (10047) 5000000,Coeff.rat (228911) 5000000],![Coeff.rat (243791) 10000000,Coeff.rat (7235447) 10000000,Coeff.rat (149) 2000000,Coeff.rat (2983481) 10000000,Coeff.rat (3623533) 10000000],![Coeff.rat (14479) 5000000,Coeff.rat (56171) 1000000,Coeff.rat (1101) 400000,Coeff.rat (857) 125000,Coeff.rat (197637) 10000000]]
    ![![Coeff.rat (350511) 10000000,Coeff.rat (349437) 10000000,Coeff.rat (2626101) 10000000,Coeff.rat (74751) 312500,Coeff.rat (179711) 2500000],![Coeff.rat (16277) 10000000,Coeff.rat (1083) 10000000,Coeff.rat (387) 5000000,Coeff.rat (377) 5000000,Coeff.rat (26111) 2500000],![Coeff.rat (1231) 78125,Coeff.rat (39233) 2500000,Coeff.rat (4108743) 5000000,Coeff.rat (2219137) 5000000,Coeff.rat (109441) 1000000],![Coeff.rat (14679) 10000000,Coeff.rat (129) 2000000,Coeff.rat (1711) 10000000,Coeff.rat (43) 500000,Coeff.rat (334353) 10000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (4333) 10000000,Coeff.rat (113) 312500],![Coeff.rat (1073) 10000000,Coeff.rat (463) 2500000],![Coeff.rat (497) 2500000,Coeff.rat (453) 2500000],![Coeff.rat (93) 312500,Coeff.rat (1299) 5000000]]
    ![![Coeff.rat (379) 2500000,Coeff.rat (3341) 10000000],![Coeff.rat (507) 5000000,Coeff.rat (1831) 10000000],![Coeff.rat (723) 2500000,Coeff.rat (291) 1000000],![Coeff.rat (27) 80000,Coeff.rat (2851) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (60974687) 10000000,Coeff.rat (2269) 5000000],![Coeff.rat (8999721) 1000000,Coeff.rat (1406181) 156250],![Coeff.rat (11249377) 1250000,Coeff.rat (44997821) 5000000],![Coeff.rat (39371) 10000000,Coeff.rat (7339) 500000]]
    ![![Coeff.rat (44998171) 5000000,Coeff.rat (3307) 10000000],![Coeff.rat (44998659) 5000000,Coeff.rat (5624727) 625000],![Coeff.rat (115513) 10000000,Coeff.rat (1069) 312500],![Coeff.rat (329) 1000000,Coeff.rat (23779) 5000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (686179) 10000000
  delta := Coeff.rat (16629) 10000000
  scale := Coeff.rat (6485881) 5000000

def model01_1 := packModel frame01_1 schur01_1 curve01_1 bounds01

theorem squares01_1 : model01_1.Squares :=
  pack_squares good01_1 frame01_1_axes

def frame01_2 : Frame := starFrame

theorem frame01_2_axes : frame01_2.axes=axes01_2 := starFrame_axes

def curve01_2 : Curve where
  right := bySign
    ![![starFlat,Coeff.rat (16459323) 10000000,Coeff.rat (2169227) 1250000,Coeff.rat (1017269) 1000000,Coeff.rat (22275989) 10000000],![Coeff.rat (49) 20,Coeff.rat (114407971) 10000000,Coeff.rat (503329) 10000000,Coeff.rat (76895983) 10000000,Coeff.rat (24639739) 10000000],![Coeff.rat (34) 5,Coeff.rat (251677) 5000000,Coeff.rat (1819637) 10000000,Coeff.rat (1657953) 10000000,Coeff.rat (269783) 5000000],![starSteep,Coeff.rat (19285887) 5000000,Coeff.rat (22800807) 5000000,Coeff.rat (6232207) 2500000,Coeff.rat (65743211) 10000000]]
    ![![starFlat,Coeff.rat (3981093) 2000000,Coeff.rat (2260547) 1250000,Coeff.rat (15837009) 10000000,Coeff.rat (37627) 250000],![Coeff.rat (6) 5,Coeff.rat (14327381) 10000000,Coeff.rat (33364897) 10000000,Coeff.rat (644473) 10000000,Coeff.rat (858657) 5000000],![Coeff.rat (34) 5,Coeff.rat (119997983) 10000000,Coeff.rat (28797) 500000,Coeff.rat (517899) 5000000,Coeff.rat (514597) 2500000],![starSteep,Coeff.rat (33805169) 10000000,Coeff.rat (62232797) 10000000,Coeff.rat (503273) 10000000,Coeff.rat (793143) 2500000]]
  left := bySign
    ![![starFlat,Coeff.rat (2488321) 1250000,Coeff.rat (14625929) 10000000,Coeff.rat (16052509) 10000000,Coeff.rat (2334269) 10000000],![starSteep,Coeff.rat (8480207) 2500000,Coeff.rat (50577851) 10000000,Coeff.rat (25167) 500000,Coeff.rat (503361) 10000000],![Coeff.rat (34) 5,Coeff.rat (33928531) 10000000,Coeff.rat (626457) 10000000,Coeff.rat (262669) 2500000,Coeff.rat (2591159) 10000000],![Coeff.rat (6) 5,Coeff.rat (824073) 1000000,Coeff.rat (499371) 250000,Coeff.rat (47681) 312500,Coeff.rat (1955721) 10000000]]
    ![![starFlat,Coeff.rat (827649) 500000,Coeff.rat (6780853) 5000000,Coeff.rat (2215283) 2500000,Coeff.rat (556959) 250000],![starSteep,Coeff.rat (38957999) 10000000,Coeff.rat (1647913) 500000,Coeff.rat (504019) 10000000,Coeff.rat (3284673) 2000000],![Coeff.rat (34) 5,Coeff.rat (251637) 5000000,Coeff.rat (5923083) 10000000,Coeff.rat (253679) 5000000,Coeff.rat (259621) 5000000],![Coeff.rat (49) 20,Coeff.rat (14999627) 1250000,Coeff.rat (4730787) 2500000,Coeff.rat (100669) 2000000,Coeff.rat (3436321) 2000000]]
  B := bySign
    ![![0,Coeff.rat (1500809) 5000000,Coeff.rat (751) 5000000,Coeff.rat (1497) 10000000,Coeff.rat (719) 625000],![0,Coeff.rat (9913681) 10000000,Coeff.rat (299) 2000000,Coeff.rat (149) 1000000,Coeff.rat (2299) 2000000],![0,Coeff.rat (2558399) 5000000,Coeff.rat (1027) 2500000,Coeff.rat (16713) 10000000,Coeff.rat (100987) 10000000],![0,Coeff.rat (474743) 2500000,Coeff.rat (1050701) 2500000,Coeff.rat (14423) 5000000,Coeff.rat (51129) 10000000]]
    ![![0,Coeff.rat (86461) 250000,Coeff.rat (1511) 10000000,Coeff.rat (1501) 10000000,Coeff.rat (5751) 5000000],![0,Coeff.rat (2605661) 2500000,Coeff.rat (791) 5000000,Coeff.rat (7011) 10000000,Coeff.rat (66491) 10000000],![0,Coeff.rat (14362381) 10000000,Coeff.rat (3007) 10000000,Coeff.rat (20031) 10000000,Coeff.rat (67917) 10000000],![0,Coeff.rat (58977) 250000,Coeff.rat (727) 5000000,Coeff.rat (1487) 10000000,Coeff.rat (11493) 10000000]]
  E := bySign
    ![![Coeff.rat (149) 2000000,Coeff.rat (149) 2000000,Coeff.rat (4937487) 10000000,Coeff.rat (149) 2000000,Coeff.rat (521213) 5000000],![Coeff.rat (149) 2000000,Coeff.rat (3300641) 5000000,Coeff.rat (149) 2000000,Coeff.rat (16874513) 5000000,Coeff.rat (7052249) 10000000],![Coeff.rat (7539) 1250000,Coeff.rat (1934249) 2000000,Coeff.rat (367) 1250000,Coeff.rat (7806251) 5000000,Coeff.rat (1834801) 10000000],![Coeff.rat (631) 10000000,Coeff.rat (13) 200000,Coeff.rat (1067) 1250000,Coeff.rat (235763) 2500000,Coeff.rat (18497) 250000]]
    ![![Coeff.rat (747) 10000000,Coeff.rat (747) 10000000,Coeff.rat (2110231) 10000000,Coeff.rat (149) 2000000,Coeff.rat (1602667) 10000000],![Coeff.rat (1561) 10000000,Coeff.rat (6202511) 10000000,Coeff.rat (53) 500000,Coeff.rat (387011) 10000000,Coeff.rat (1369) 78125],![Coeff.rat (1399) 5000000,Coeff.rat (1628011) 10000000,Coeff.rat (1503829) 5000000,Coeff.rat (7592453) 10000000,Coeff.rat (2474703) 10000000],![Coeff.rat (67) 1000000,Coeff.rat (1233203) 10000000,Coeff.rat (147) 2000000,Coeff.rat (93) 1250000,Coeff.rat (1514241) 10000000]]
  taper := ![true,true,false,true]
  eta0 := bySign
    ![![Coeff.rat (3240779) 5000000,Coeff.rat (3341) 10000000],![Coeff.rat (1857) 10000000,Coeff.rat (361) 2000000],![Coeff.rat (549) 10000000,Coeff.rat (773) 2500000],![Coeff.rat (359123) 5000000,Coeff.rat (4761) 10000000]]
    ![![Coeff.rat (879403) 5000000,Coeff.rat (113) 625000],![Coeff.rat (2157) 10000000,Coeff.rat (3739) 10000000],![Coeff.rat (2591) 10000000,Coeff.rat (3361) 10000000],![Coeff.rat (614083) 10000000,Coeff.rat (1471) 5000000]]
  eta1 := bySign
    ![![Coeff.rat (31658717) 10000000,Coeff.rat (3331) 10000000],![Coeff.rat (22499141) 2500000,Coeff.rat (89995649) 10000000],![Coeff.rat (60029689) 10000000,Coeff.rat (2997) 10000000],![Coeff.rat (531623) 5000000,Coeff.rat (3507) 5000000]]
    ![![Coeff.rat (34359899) 10000000,Coeff.rat (89995647) 10000000],![Coeff.rat (89996573) 10000000,Coeff.rat (1733) 5000000],![Coeff.rat (44276623) 5000000,Coeff.rat (1839) 5000000],![Coeff.rat (1792819) 5000000,Coeff.rat (1891) 5000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,Coeff.rat (5) 4,0,0]
  add3 := bySign
    ![0,0,0,Coeff.rat (5) 4]
    ![0,0,0,0]
  beta := Coeff.rat (21343769) 2500000
  delta := Coeff.rat (851901) 1000000
  scale := Coeff.rat (1) 1

def model01_2 := packModel frame01_2 schur01_2 curve01_2 bounds01

theorem squares01_2 : model01_2.Squares :=
  pack_squares good01_2 frame01_2_axes

def frame01_3 : Frame := ⟨Coeff.rat (1249593) 1250000,Coeff.rat (1250407) 1250000,![Coeff.rat (-54893) 9996744,Coeff.rat (-13742645) 9996744,Coeff.rat (4093739) 9996744,Coeff.rat (7135751) 4998372],![Coeff.rat (7040803) 5001628,Coeff.rat (-2638381) 10003256,Coeff.rat (-7047365) 10003256,Coeff.rat (-2155709) 10003256]⟩

theorem frame01_3_axes : frame01_3.axes=axes01_3 := by
  norm_num [frame01_3,Frame.axes,axes01_3]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve01_3 : Curve where
  right := bySign
    ![![Coeff.rat (889973) 500000,Coeff.rat (4517861) 2500000,Coeff.rat (19073941) 10000000,Coeff.rat (251669) 5000000,Coeff.rat (21706681) 10000000],![Coeff.rat (36452013) 10000000,Coeff.rat (59483417) 5000000,Coeff.rat (50333) 1000000,Coeff.rat (503331) 10000000,Coeff.rat (277543) 156250],![Coeff.rat (7499343) 10000000,Coeff.rat (4544071) 5000000,Coeff.rat (6135217) 10000000,Coeff.rat (104033) 2000000,Coeff.rat (211217) 100000],![Coeff.rat (432503) 125000,Coeff.rat (35585333) 10000000,Coeff.rat (13078241) 5000000,Coeff.rat (125697) 2500000,Coeff.rat (235319) 100000]]
    ![![Coeff.rat (17586151) 10000000,Coeff.rat (8574737) 5000000,Coeff.rat (23852867) 10000000,Coeff.rat (904979) 2500000,Coeff.rat (783763) 2500000],![Coeff.rat (35812423) 10000000,Coeff.rat (4306623) 2000000,Coeff.rat (503327) 10000000,Coeff.rat (3584371) 10000000,Coeff.rat (485149) 5000000],![Coeff.rat (36362939) 10000000,Coeff.rat (34099787) 10000000,Coeff.rat (12801977) 5000000,Coeff.rat (3475587) 10000000,Coeff.rat (1665639) 5000000],![Coeff.rat (34792519) 10000000,Coeff.rat (12536083) 2500000,Coeff.rat (9539589) 5000000,Coeff.rat (582253) 10000000,Coeff.rat (34747) 312500]]
  left := bySign
    ![![Coeff.rat (1971077) 1000000,Coeff.rat (15076153) 10000000,Coeff.rat (5365539) 2000000,Coeff.rat (1321839) 2500000,Coeff.rat (276791) 2500000],![Coeff.rat (36356637) 10000000,Coeff.rat (19253891) 5000000,Coeff.rat (33374597) 10000000,Coeff.rat (100667) 2000000,Coeff.rat (110803) 400000],![Coeff.rat (2622757) 2500000,Coeff.rat (114801) 40000,Coeff.rat (251679) 5000000,Coeff.rat (498827) 2500000,Coeff.rat (580171) 2000000],![Coeff.rat (846837) 400000,Coeff.rat (10448997) 5000000,Coeff.rat (54067841) 10000000,Coeff.rat (104637) 1000000,Coeff.rat (3077659) 10000000]]
    ![![Coeff.rat (19820351) 10000000,Coeff.rat (18851291) 10000000,Coeff.rat (10876283) 5000000,Coeff.rat (50333) 1000000,Coeff.rat (22731127) 10000000],![Coeff.rat (7184171) 2000000,Coeff.rat (17171659) 5000000,Coeff.rat (32292053) 10000000,Coeff.rat (503253) 10000000,Coeff.rat (3810549) 2000000],![Coeff.rat (10309497) 10000000,Coeff.rat (709153) 1250000,Coeff.rat (146467) 312500,Coeff.rat (264283) 5000000,Coeff.rat (1231209) 625000],![Coeff.rat (10216541) 1000000,Coeff.rat (77409759) 10000000,Coeff.rat (50353) 1000000,Coeff.rat (31473) 625000,Coeff.rat (3303549) 2000000]]
  B := bySign
    ![![0,Coeff.rat (327281) 1250000,Coeff.rat (787) 5000000,Coeff.rat (47) 312500,Coeff.rat (42457) 10000000],![0,Coeff.rat (8629529) 10000000,Coeff.rat (373) 2500000,Coeff.rat (149) 1000000,Coeff.rat (11493) 10000000],![0,Coeff.rat (311) 2000000,Coeff.rat (61) 400000,Coeff.rat (301) 2000000,Coeff.rat (5751) 5000000],![0,Coeff.rat (4510931) 10000000,Coeff.rat (157) 1250000,Coeff.rat (157) 1250000,Coeff.rat (10811) 10000000]]
    ![![0,Coeff.rat (1041831) 2500000,Coeff.rat (811) 5000000,Coeff.rat (1497) 10000000,Coeff.rat (19907) 10000000],![0,Coeff.rat (64477) 400000,Coeff.rat (1199) 5000000,Coeff.rat (749) 5000000,Coeff.rat (1401) 400000],![0,Coeff.rat (66333) 5000000,Coeff.rat (1277) 10000000,Coeff.rat (34417) 5000000,Coeff.rat (2163) 2000000],![0,Coeff.rat (1512079) 10000000,Coeff.rat (39) 250000,Coeff.rat (3873) 10000000,Coeff.rat (38227) 10000000]]
  E := bySign
    ![![Coeff.rat (2511) 10000000,Coeff.rat (1199) 500000,Coeff.rat (6057) 10000000,Coeff.rat (1977) 10000000,Coeff.rat (1638851) 10000000],![Coeff.rat (2537) 10000000,Coeff.rat (49113) 5000000,Coeff.rat (3744353) 10000000,Coeff.rat (93) 1250000,Coeff.rat (11663) 78125],![Coeff.rat (19399) 1250000,Coeff.rat (3002581) 10000000,Coeff.rat (55439) 312500,Coeff.rat (2079771) 10000000,Coeff.rat (154961) 10000000],![Coeff.rat (7221) 5000000,Coeff.rat (331177) 10000000,Coeff.rat (2325657) 10000000,Coeff.rat (2072257) 10000000,Coeff.rat (976417) 5000000]]
    ![![Coeff.rat (1263) 5000000,Coeff.rat (13317) 2000000,Coeff.rat (553) 5000000,Coeff.rat (751) 10000000,Coeff.rat (5849) 1250000],![Coeff.rat (15739) 2000000,Coeff.rat (27511) 5000000,Coeff.rat (75921) 625000,Coeff.rat (4744749) 10000000,Coeff.rat (54543) 2500000],![Coeff.rat (129537) 10000000,Coeff.rat (629) 500000,Coeff.rat (97263) 10000000,Coeff.rat (332851) 2000000,Coeff.rat (28577) 500000],![Coeff.rat (503) 2000000,Coeff.rat (6817) 10000000,Coeff.rat (712087) 2500000,Coeff.rat (3849053) 10000000,Coeff.rat (2892683) 10000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (82767) 2000000,Coeff.rat (3363) 10000000],![Coeff.rat (2071) 5000000,Coeff.rat (3333) 10000000],![Coeff.rat (1673) 5000000,Coeff.rat (3333) 10000000],![Coeff.rat (21473) 10000000,Coeff.rat (12861) 2000000]]
    ![![Coeff.rat (1551) 5000000,Coeff.rat (1663) 5000000],![Coeff.rat (43) 125000,Coeff.rat (87) 250000],![Coeff.rat (29247) 5000000,Coeff.rat (18403) 2000000],![Coeff.rat (661) 2000000,Coeff.rat (1637) 5000000]]
  eta1 := bySign
    ![![Coeff.rat (36765173) 10000000,Coeff.rat (1693) 5000000],![Coeff.rat (82538181) 10000000,Coeff.rat (3331) 10000000],![Coeff.rat (1657) 5000000,Coeff.rat (1663) 5000000],![Coeff.rat (30859843) 5000000,Coeff.rat (14479) 2500000]]
    ![![Coeff.rat (16067349) 2500000,Coeff.rat (1649) 5000000],![Coeff.rat (41383237) 5000000,Coeff.rat (141) 400000],![Coeff.rat (16009) 2500000,Coeff.rat (4159) 400000],![Coeff.rat (3231) 10000000,Coeff.rat (103) 312500]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (243957) 31250
  delta := Coeff.rat (1463243) 10000000
  scale := Coeff.rat (9270643) 10000000

def model01_3 := packModel frame01_3 schur01_3 curve01_3 bounds01

theorem squares01_3 : model01_3.Squares :=
  pack_squares good01_3 frame01_3_axes

def models01 : Fin 4 → Model := ![model01_0,model01_1,model01_2,model01_3]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.squares01_0
#print axioms KuramotoCore.Round12.SmallArc.squares01_1
#print axioms KuramotoCore.Round12.SmallArc.squares01_2
#print axioms KuramotoCore.Round12.SmallArc.squares01_3
