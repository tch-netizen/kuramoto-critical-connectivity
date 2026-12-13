import SmallModelPack
import SmallSchur27

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open SmallSign

def bounds27 : Bounds where
  x0 := ![Coeff.rat (502708029875001) 500000000000000,Coeff.rat (268020445675001) 500000000000000,Coeff.rat (-458867133299999) 500000000000000,Coeff.rat (-153164189187499) 500000000000000]
  x1 := ![Coeff.rat (251354014937501) 500000000000000,Coeff.rat (124363503354167) 125000000000000,Coeff.rat (-226129550718749) 500000000000000,Coeff.rat (-404518204124999) 500000000000000]
  y1 := ![Coeff.rat (125000000606093) 250000000000000,Coeff.rat (48830446901263) 500000000000000,Coeff.rat (-499999995151259) 1000000000000000,Coeff.rat (1) 500000000000000]
  y3 := ![Coeff.rat (125000000606093) 250000000000000,Coeff.rat (1) 500000000000000,Coeff.rat (-499999995151259) 1000000000000000,Coeff.rat (48830446901263) 500000000000000]
  i1 := Coeff.rat (108964003676661) 100000000000000
  i3 := Coeff.rat (108964003676661) 100000000000000

def frame27_0 : Frame := ⟨Coeff.rat (8499147) 10000000,Coeff.rat (11500853) 10000000,![Coeff.rat (26392) 8499147,Coeff.rat (-12734560) 8499147,Coeff.rat (207984) 2833049,Coeff.rat (12837289) 8499147],![Coeff.rat (2157683) 1642979,Coeff.rat (-3479863) 11500853,Coeff.rat (-10143395) 11500853,Coeff.rat (-485904) 1642979]⟩

theorem frame27_0_axes : frame27_0.axes=axes27_0 := by
  norm_num [frame27_0,Frame.axes,axes27_0]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve27_0 : Curve where
  right := bySign
    ![![Coeff.rat (4870029) 2500000,Coeff.rat (6395159) 5000000,Coeff.rat (8034237) 5000000,Coeff.rat (13207) 250000,Coeff.rat (28469013) 10000000],![Coeff.rat (23196473) 10000000,Coeff.rat (352999) 2500000,Coeff.rat (28477911) 2500000,Coeff.rat (568531) 10000000,Coeff.rat (4115153) 5000000],![Coeff.rat (34104017) 10000000,Coeff.rat (177033) 2500000,Coeff.rat (876363) 400000,Coeff.rat (366821) 5000000,Coeff.rat (1404887) 1250000],![Coeff.rat (32374353) 10000000,Coeff.rat (15971893) 5000000,Coeff.rat (3822027) 625000,Coeff.rat (801) 16000,Coeff.rat (8896317) 10000000]]
    ![![Coeff.rat (509103) 250000,Coeff.rat (24693261) 10000000,Coeff.rat (20298607) 10000000,Coeff.rat (221711) 156250,Coeff.rat (2140647) 10000000],![Coeff.rat (310161) 400000,Coeff.rat (125203) 2000000,Coeff.rat (6970343) 5000000,Coeff.rat (697549) 400000,Coeff.rat (2360887) 10000000],![Coeff.rat (59774839) 5000000,Coeff.rat (27638341) 10000000,Coeff.rat (3082157) 10000000,Coeff.rat (1760419) 2500000,Coeff.rat (3914933) 10000000],![Coeff.rat (29983923) 10000000,Coeff.rat (251393) 100000,Coeff.rat (6090627) 2500000,Coeff.rat (12284597) 2500000,Coeff.rat (502167) 10000000]]
  left := bySign
    ![![Coeff.rat (10112353) 5000000,Coeff.rat (5841133) 2500000,Coeff.rat (28487703) 10000000,Coeff.rat (1105901) 10000000,Coeff.rat (719047) 10000000],![Coeff.rat (29445639) 10000000,Coeff.rat (21839431) 10000000,Coeff.rat (21110377) 5000000,Coeff.rat (115451) 1250000,Coeff.rat (2437533) 10000000],![Coeff.rat (11741487) 1000000,Coeff.rat (119539849) 10000000,Coeff.rat (341983) 1250000,Coeff.rat (45781) 80000,Coeff.rat (2889017) 10000000],![Coeff.rat (1857587) 2000000,Coeff.rat (1205767) 10000000,Coeff.rat (24654367) 10000000,Coeff.rat (178061) 2000000,Coeff.rat (1875311) 10000000]]
    ![![Coeff.rat (9659251) 5000000,Coeff.rat (7881949) 5000000,Coeff.rat (13397231) 10000000,Coeff.rat (5039793) 10000000,Coeff.rat (2825171) 1250000],![Coeff.rat (30520251) 10000000,Coeff.rat (45313047) 10000000,Coeff.rat (12368397) 5000000,Coeff.rat (389777) 62500,Coeff.rat (9080409) 10000000],![Coeff.rat (37334417) 10000000,Coeff.rat (16172757) 10000000,Coeff.rat (112651) 2000000,Coeff.rat (622809) 10000000,Coeff.rat (3087211) 2500000],![Coeff.rat (10758733) 5000000,Coeff.rat (12371357) 2000000,Coeff.rat (25723587) 5000000,Coeff.rat (89048311) 10000000,Coeff.rat (28964309) 10000000]]
  B := bySign
    ![![0,Coeff.rat (517) 2500000,Coeff.rat (87) 625000,Coeff.rat (1559) 10000000,Coeff.rat (10129) 5000000],![0,Coeff.rat (8003) 2500000,Coeff.rat (7) 250000,Coeff.rat (127) 500000,Coeff.rat (51) 50000],![0,Coeff.rat (3357) 5000000,Coeff.rat (5621) 1250000,Coeff.rat (7317) 625000,Coeff.rat (317) 312500],![0,Coeff.rat (67) 2500000,Coeff.rat (283) 10000000,Coeff.rat (9289) 10000000,Coeff.rat (32933) 5000000]]
    ![![0,Coeff.rat (23) 1250000,Coeff.rat (121) 5000000,Coeff.rat (319) 10000000,Coeff.rat (10113) 10000000],![0,Coeff.rat (73) 2500000,Coeff.rat (27) 1000000,Coeff.rat (287) 10000000,Coeff.rat (509) 500000],![0,Coeff.rat (51) 1250000,Coeff.rat (40423) 10000000,Coeff.rat (75529) 5000000,Coeff.rat (5059) 5000000],![0,Coeff.rat (3901) 10000000,Coeff.rat (443) 2000000,Coeff.rat (531) 5000000,Coeff.rat (10941) 10000000]]
  E := bySign
    ![![Coeff.rat (45407) 2500000,Coeff.rat (6941) 312500,Coeff.rat (26311) 10000000,Coeff.rat (4353) 5000000,Coeff.rat (2859357) 10000000],![Coeff.rat (20989) 1250000,Coeff.rat (100149) 10000000,Coeff.rat (212763) 10000000,Coeff.rat (273847) 2000000,Coeff.rat (698829) 10000000],![Coeff.rat (22409) 10000000,Coeff.rat (77713) 500000,Coeff.rat (313973) 5000000,Coeff.rat (664577) 5000000,Coeff.rat (37053) 400000],![Coeff.rat (71601) 10000000,Coeff.rat (178409) 10000000,Coeff.rat (7819) 312500,Coeff.rat (173479) 10000000,Coeff.rat (41307) 2500000]]
    ![![Coeff.rat (20023) 1000000,Coeff.rat (33) 5000000,Coeff.rat (269603) 5000000,Coeff.rat (27479) 5000000,Coeff.rat (517707) 10000000],![Coeff.rat (279297) 10000000,Coeff.rat (426393) 10000000,Coeff.rat (286879) 10000000,Coeff.rat (1444989) 5000000,Coeff.rat (380259) 10000000],![Coeff.rat (257) 1000000,Coeff.rat (1202759) 2500000,Coeff.rat (9177477) 10000000,Coeff.rat (461873) 5000000,Coeff.rat (904077) 10000000],![Coeff.rat (11477) 1000000,Coeff.rat (5651) 1250000,Coeff.rat (25751) 10000000,Coeff.rat (4507) 10000000,Coeff.rat (470433) 500000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (89997821) 10000000,Coeff.rat (89997097) 10000000],![Coeff.rat (89999331) 10000000,Coeff.rat (89999117) 10000000],![Coeff.rat (14840231) 10000000,Coeff.rat (8159) 10000000],![Coeff.rat (89999267) 10000000,Coeff.rat (89999009) 10000000]]
    ![![Coeff.rat (8999941) 1000000,Coeff.rat (45158361) 10000000],![Coeff.rat (44999519) 5000000,Coeff.rat (89998957) 10000000],![Coeff.rat (19949) 2000000,Coeff.rat (47037) 10000000],![Coeff.rat (89998431) 10000000,Coeff.rat (449989) 50000]]
  eta1 := bySign
    ![![Coeff.rat (1021) 10000000,Coeff.rat (601) 5000000],![Coeff.rat (7) 400000,Coeff.rat (13) 400000],![Coeff.rat (597) 10000000,Coeff.rat (67) 1000000],![Coeff.rat (177) 5000000,Coeff.rat (193) 5000000]]
    ![![Coeff.rat (9) 1000000,Coeff.rat (67) 2000000],![Coeff.rat (93) 2500000,Coeff.rat (41) 1000000],![Coeff.rat (339) 5000000,Coeff.rat (27) 400000],![Coeff.rat (581) 10000000,Coeff.rat (861) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (68014503) 5000000
  delta := Coeff.rat (40872527) 10000000
  scale := Coeff.rat (8077661) 5000000

def model27_0 := packModel frame27_0 schur27_0 curve27_0 bounds27

theorem squares27_0 : model27_0.Squares :=
  pack_squares good27_0 frame27_0_axes

def frame27_1 : Frame := ⟨Coeff.rat (4993091) 5000000,Coeff.rat (5006909) 5000000,![Coeff.rat (2024111) 9986182,Coeff.rat (-7172530) 4993091,Coeff.rat (119467) 4993091,Coeff.rat (6784074) 4993091],![Coeff.rat (13867887) 10013818,Coeff.rat (-2624787) 10013818,Coeff.rat (-5915941) 5006909,Coeff.rat (-1912016) 5006909]⟩

theorem frame27_1_axes : frame27_1.axes=axes27_1 := by
  norm_num [frame27_1,Frame.axes,axes27_1]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve27_1 : Curve where
  right := bySign
    ![![Coeff.rat (19544149) 10000000,Coeff.rat (7127753) 5000000,Coeff.rat (19843957) 10000000,Coeff.rat (508597) 10000000,Coeff.rat (119889) 62500],![Coeff.rat (17256919) 10000000,Coeff.rat (3873261) 2500000,Coeff.rat (26826491) 5000000,Coeff.rat (119997491) 10000000,Coeff.rat (10426693) 5000000],![Coeff.rat (22197969) 10000000,Coeff.rat (22263219) 10000000,Coeff.rat (1365691) 10000000,Coeff.rat (476989) 2500000,Coeff.rat (84263) 500000],![Coeff.rat (2151471) 500000,Coeff.rat (12717881) 2000000,Coeff.rat (40301607) 10000000,Coeff.rat (50559) 1000000,Coeff.rat (11186721) 10000000]]
    ![![Coeff.rat (2100179) 1000000,Coeff.rat (10290571) 5000000,Coeff.rat (7292379) 2500000,Coeff.rat (687573) 5000000,Coeff.rat (233727) 1250000],![Coeff.rat (22093) 20000,Coeff.rat (253661) 2500000,Coeff.rat (11019257) 2500000,Coeff.rat (748829) 5000000,Coeff.rat (2893359) 10000000],![Coeff.rat (119925873) 10000000,Coeff.rat (119995599) 10000000,Coeff.rat (371809) 5000000,Coeff.rat (176521) 1000000,Coeff.rat (4758959) 10000000],![Coeff.rat (19328079) 5000000,Coeff.rat (476821) 125000,Coeff.rat (40359131) 10000000,Coeff.rat (3231) 50000,Coeff.rat (1321999) 10000000]]
  left := bySign
    ![![Coeff.rat (1706141) 1000000,Coeff.rat (17720109) 10000000,Coeff.rat (20206509) 10000000,Coeff.rat (4325383) 5000000,Coeff.rat (1694181) 10000000],![Coeff.rat (13888993) 5000000,Coeff.rat (24044491) 10000000,Coeff.rat (5465089) 2500000,Coeff.rat (7582891) 2000000,Coeff.rat (501283) 10000000],![Coeff.rat (1176113) 125000,Coeff.rat (2656293) 625000,Coeff.rat (324243) 1250000,Coeff.rat (456439) 1000000,Coeff.rat (3071187) 10000000],![Coeff.rat (7544819) 10000000,Coeff.rat (2302197) 2500000,Coeff.rat (11923813) 10000000,Coeff.rat (16513) 78125,Coeff.rat (2754487) 10000000]]
    ![![Coeff.rat (7672637) 5000000,Coeff.rat (10430777) 10000000,Coeff.rat (1632113) 1250000,Coeff.rat (500587) 10000000,Coeff.rat (7995043) 5000000],![Coeff.rat (28620003) 10000000,Coeff.rat (9092091) 2500000,Coeff.rat (13563133) 5000000,Coeff.rat (3237) 62500,Coeff.rat (9443793) 5000000],![Coeff.rat (12014751) 2500000,Coeff.rat (6799663) 2000000,Coeff.rat (298791) 5000000,Coeff.rat (217593) 2500000,Coeff.rat (277359) 2500000],![Coeff.rat (9807807) 2500000,Coeff.rat (74244737) 10000000,Coeff.rat (256163) 5000000,Coeff.rat (504667) 10000000,Coeff.rat (7482539) 5000000]]
  B := bySign
    ![![0,Coeff.rat (7993) 2500000,Coeff.rat (199) 2000000,Coeff.rat (473) 5000000,Coeff.rat (1159) 156250],![0,Coeff.rat (261) 1000000,Coeff.rat (331) 10000000,Coeff.rat (9) 200000,Coeff.rat (1077) 1000000],![0,Coeff.rat (437) 400000,Coeff.rat (827) 156250,Coeff.rat (102081) 10000000,Coeff.rat (10197) 10000000],![0,Coeff.rat (317) 2500000,Coeff.rat (3417) 2500000,Coeff.rat (24357) 10000000,Coeff.rat (10319) 10000000]]
    ![![0,Coeff.rat (21) 1250000,Coeff.rat (13) 625000,Coeff.rat (609) 250000,Coeff.rat (10251) 10000000],![0,Coeff.rat (4913) 1000000,Coeff.rat (627) 2000000,Coeff.rat (20051) 5000000,Coeff.rat (5057) 5000000],![0,Coeff.rat (193261) 10000000,Coeff.rat (9879) 10000000,Coeff.rat (53859) 10000000,Coeff.rat (191231) 10000000],![0,Coeff.rat (637) 10000000,Coeff.rat (411) 5000000,Coeff.rat (6689) 10000000,Coeff.rat (45957) 10000000]]
  E := bySign
    ![![Coeff.rat (237437) 10000000,Coeff.rat (286293) 10000000,Coeff.rat (2297) 2500000,Coeff.rat (138799) 2000000,Coeff.rat (15781) 500000],![Coeff.rat (134131) 10000000,Coeff.rat (255053) 10000000,Coeff.rat (60113) 10000000,Coeff.rat (1103) 500000,Coeff.rat (395543) 1000000],![Coeff.rat (58061) 10000000,Coeff.rat (4053) 625000,Coeff.rat (9379837) 10000000,Coeff.rat (44463) 1000000,Coeff.rat (612643) 2500000],![Coeff.rat (116209) 2000000,Coeff.rat (219021) 10000000,Coeff.rat (6759) 625000,Coeff.rat (1171409) 2000000,Coeff.rat (642961) 10000000]]
    ![![Coeff.rat (30419) 1250000,Coeff.rat (209229) 10000000,Coeff.rat (150471) 10000000,Coeff.rat (5623) 200000,Coeff.rat (218023) 5000000],![Coeff.rat (141803) 10000000,Coeff.rat (7561) 500000,Coeff.rat (904809) 10000000,Coeff.rat (4793) 500000,Coeff.rat (52177) 2000000],![Coeff.rat (20209) 2500000,Coeff.rat (213209) 5000000,Coeff.rat (241747) 625000,Coeff.rat (3346087) 5000000,Coeff.rat (58567) 1000000],![Coeff.rat (447913) 10000000,Coeff.rat (47503) 10000000,Coeff.rat (829337) 5000000,Coeff.rat (8359) 10000000,Coeff.rat (221541) 1000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (84818111) 10000000,Coeff.rat (2139) 10000000],![Coeff.rat (13653) 5000000,Coeff.rat (153) 312500],![Coeff.rat (31439) 5000000,Coeff.rat (219) 1000000],![Coeff.rat (22499711) 2500000,Coeff.rat (44999227) 5000000]]
    ![![Coeff.rat (42711999) 5000000,Coeff.rat (73) 400000],![Coeff.rat (33087) 10000000,Coeff.rat (4997) 2500000],![Coeff.rat (441) 1250000,Coeff.rat (1109) 2500000],![Coeff.rat (8218387) 5000000,Coeff.rat (659) 2000000]]
  eta1 := bySign
    ![![Coeff.rat (1036101) 2000000,Coeff.rat (2501) 10000000],![Coeff.rat (28843) 10000000,Coeff.rat (2579) 5000000],![Coeff.rat (293) 5000000,Coeff.rat (669) 10000000],![Coeff.rat (81) 2000000,Coeff.rat (117) 2000000]]
    ![![Coeff.rat (896177) 2000000,Coeff.rat (141) 2000000],![Coeff.rat (4661) 2000000,Coeff.rat (679) 10000000],![Coeff.rat (717) 2500000,Coeff.rat (3917) 5000000],![Coeff.rat (1067) 2000000,Coeff.rat (2599) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (51368647) 2500000
  delta := Coeff.rat (39147) 1250000
  scale := Coeff.rat (1006679) 625000

def model27_1 := packModel frame27_1 schur27_1 curve27_1 bounds27

theorem squares27_1 : model27_1.Squares :=
  pack_squares good27_1 frame27_1_axes

def frame27_2 : Frame := ⟨Coeff.rat (1787979) 2000000,Coeff.rat (2212021) 2000000,![Coeff.rat (116609) 8939895,Coeff.rat (-13151444) 8939895,Coeff.rat (107743) 8939895,Coeff.rat (13457297) 8939895],![Coeff.rat (14699327) 11060105,Coeff.rat (-3138504) 11060105,Coeff.rat (-1596753) 1580015,Coeff.rat (-3042908) 11060105]⟩

theorem frame27_2_axes : frame27_2.axes=axes27_2 := by
  norm_num [frame27_2,Frame.axes,axes27_2]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve27_2 : Curve where
  right := bySign
    ![![Coeff.rat (21561557) 10000000,Coeff.rat (395947) 250000,Coeff.rat (15333313) 10000000,Coeff.rat (14783143) 10000000,Coeff.rat (24466367) 10000000],![Coeff.rat (2774713) 2000000,Coeff.rat (14208321) 5000000,Coeff.rat (18753009) 5000000,Coeff.rat (59999177) 5000000,Coeff.rat (11903647) 10000000],![Coeff.rat (7519487) 1250000,Coeff.rat (473667) 5000000,Coeff.rat (7065711) 10000000,Coeff.rat (9459109) 5000000,Coeff.rat (2554049) 5000000],![Coeff.rat (29646861) 10000000,Coeff.rat (4316793) 1250000,Coeff.rat (53956791) 10000000,Coeff.rat (65841) 1250000,Coeff.rat (14135371) 10000000]]
    ![![Coeff.rat (4207437) 2000000,Coeff.rat (12645113) 5000000,Coeff.rat (5164533) 2000000,Coeff.rat (482931) 400000,Coeff.rat (311349) 5000000],![Coeff.rat (12544571) 10000000,Coeff.rat (1516681) 10000000,Coeff.rat (1016573) 10000000,Coeff.rat (2392931) 625000,Coeff.rat (2826431) 10000000],![Coeff.rat (119589857) 10000000,Coeff.rat (119627341) 10000000,Coeff.rat (16611281) 2000000,Coeff.rat (811979) 10000000,Coeff.rat (604309) 2500000],![Coeff.rat (30536203) 10000000,Coeff.rat (11110717) 5000000,Coeff.rat (36191049) 10000000,Coeff.rat (17459799) 5000000,Coeff.rat (25547003) 10000000]]
  left := bySign
    ![![Coeff.rat (20970341) 10000000,Coeff.rat (27125507) 10000000,Coeff.rat (22034047) 10000000,Coeff.rat (15852623) 10000000,Coeff.rat (6361) 78125],![Coeff.rat (3607693) 1250000,Coeff.rat (12854579) 5000000,Coeff.rat (3877859) 2000000,Coeff.rat (56678363) 10000000,Coeff.rat (802341) 5000000],![Coeff.rat (2997797) 250000,Coeff.rat (119998753) 10000000,Coeff.rat (52292981) 5000000,Coeff.rat (352791) 5000000,Coeff.rat (6681887) 10000000],![Coeff.rat (8052273) 10000000,Coeff.rat (394319) 2500000,Coeff.rat (9903287) 5000000,Coeff.rat (548151) 2000000,Coeff.rat (665377) 2500000]]
    ![![Coeff.rat (21548551) 10000000,Coeff.rat (16924991) 10000000,Coeff.rat (12613627) 10000000,Coeff.rat (12157603) 10000000,Coeff.rat (820839) 312500],![Coeff.rat (29250789) 10000000,Coeff.rat (16349369) 5000000,Coeff.rat (41124871) 10000000,Coeff.rat (47178789) 10000000,Coeff.rat (20563167) 10000000],![Coeff.rat (55040389) 10000000,Coeff.rat (3216723) 10000000,Coeff.rat (5533381) 2500000,Coeff.rat (648373) 10000000,Coeff.rat (850273) 2500000],![Coeff.rat (1637633) 1250000,Coeff.rat (14428541) 5000000,Coeff.rat (29999647) 2500000,Coeff.rat (119998149) 10000000,Coeff.rat (25779013) 5000000]]
  B := bySign
    ![![0,Coeff.rat (4637) 5000000,Coeff.rat (421) 10000000,Coeff.rat (7) 80000,Coeff.rat (26603) 10000000],![0,Coeff.rat (11013) 10000000,Coeff.rat (521) 5000000,Coeff.rat (949) 10000000,Coeff.rat (6953) 1000000],![0,Coeff.rat (7197) 10000000,Coeff.rat (3737) 10000000,Coeff.rat (139) 156250,Coeff.rat (3969) 1250000],![0,Coeff.rat (211) 5000000,Coeff.rat (1963) 2500000,Coeff.rat (524) 78125,Coeff.rat (5133) 5000000]]
    ![![0,Coeff.rat (23423) 10000000,Coeff.rat (957) 10000000,Coeff.rat (939) 10000000,Coeff.rat (16917) 10000000],![0,Coeff.rat (227) 5000000,Coeff.rat (223) 5000000,Coeff.rat (93) 1250000,Coeff.rat (2187) 2000000],![0,Coeff.rat (611) 10000000,Coeff.rat (657) 10000000,Coeff.rat (7243) 5000000,Coeff.rat (10243) 10000000],![0,Coeff.rat (2421) 10000000,Coeff.rat (293) 5000000,Coeff.rat (447) 5000000,Coeff.rat (10933) 10000000]]
  E := bySign
    ![![Coeff.rat (93171) 10000000,Coeff.rat (29377) 2500000,Coeff.rat (8811) 5000000,Coeff.rat (1089) 2000000,Coeff.rat (2638693) 10000000],![Coeff.rat (89729) 10000000,Coeff.rat (94061) 5000000,Coeff.rat (10093) 5000000,Coeff.rat (2207) 312500,Coeff.rat (338843) 2500000],![Coeff.rat (17437) 2500000,Coeff.rat (96297) 500000,Coeff.rat (1791) 500000,Coeff.rat (4397) 400000,Coeff.rat (15967) 250000],![Coeff.rat (5739) 10000000,Coeff.rat (91) 400000,Coeff.rat (48331) 10000000,Coeff.rat (343719) 10000000,Coeff.rat (26033) 1000000]]
    ![![Coeff.rat (16733) 2000000,Coeff.rat (38949) 2500000,Coeff.rat (15213) 10000000,Coeff.rat (787) 2000000,Coeff.rat (3297069) 10000000],![Coeff.rat (89847) 10000000,Coeff.rat (51503) 5000000,Coeff.rat (88711) 10000000,Coeff.rat (436821) 10000000,Coeff.rat (847089) 10000000],![Coeff.rat (8547) 1250000,Coeff.rat (2687551) 10000000,Coeff.rat (16029) 2000000,Coeff.rat (16839) 250000,Coeff.rat (447801) 2000000],![Coeff.rat (623) 2000000,Coeff.rat (17) 2500000,Coeff.rat (1) 62500,Coeff.rat (353) 10000000,Coeff.rat (1403423) 5000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (89996223) 10000000,Coeff.rat (44998737) 5000000],![Coeff.rat (44999537) 5000000,Coeff.rat (88569461) 10000000],![Coeff.rat (17999613) 2000000,Coeff.rat (157) 1000000],![Coeff.rat (89998541) 10000000,Coeff.rat (2923783) 400000]]
    ![![Coeff.rat (41150051) 5000000,Coeff.rat (44998621) 5000000],![Coeff.rat (89998513) 10000000,Coeff.rat (22499561) 2500000],![Coeff.rat (1453) 1250000,Coeff.rat (1501) 1000000],![Coeff.rat (17347887) 2000000,Coeff.rat (89998533) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (77) 2500000,Coeff.rat (151) 2500000],![Coeff.rat (19) 500000,Coeff.rat (1847) 10000000],![Coeff.rat (703) 10000000,Coeff.rat (737) 5000000],![Coeff.rat (1) 20000,Coeff.rat (539) 5000000]]
    ![![Coeff.rat (73) 2000000,Coeff.rat (229) 2000000],![Coeff.rat (403) 10000000,Coeff.rat (321) 5000000],![Coeff.rat (1127) 10000000,Coeff.rat (839) 10000000],![Coeff.rat (38031) 5000000,Coeff.rat (299) 5000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (38956597) 5000000
  delta := Coeff.rat (5202313) 1250000
  scale := Coeff.rat (8330893) 5000000

def model27_2 := packModel frame27_2 schur27_2 curve27_2 bounds27

theorem squares27_2 : model27_2.Squares :=
  pack_squares good27_2 frame27_2_axes

def frame27_3 : Frame := ⟨Coeff.rat (995207) 1000000,Coeff.rat (1004793) 1000000,![Coeff.rat (15071) 995207,Coeff.rat (-14440083) 9952070,Coeff.rat (1137) 15194,Coeff.rat (2968817) 1990414],![Coeff.rat (13922603) 10047930,Coeff.rat (-2773307) 10047930,Coeff.rat (-10440871) 10047930,Coeff.rat (-1039003) 3349310]⟩

theorem frame27_3_axes : frame27_3.axes=axes27_3 := by
  norm_num [frame27_3,Frame.axes,axes27_3]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve27_3 : Curve where
  right := bySign
    ![![Coeff.rat (19598549) 10000000,Coeff.rat (27399927) 10000000,Coeff.rat (2932511) 2000000,Coeff.rat (501161) 10000000,Coeff.rat (2198937) 1250000],![Coeff.rat (4359659) 2500000,Coeff.rat (709937) 10000000,Coeff.rat (75171367) 10000000,Coeff.rat (514959) 10000000,Coeff.rat (6836937) 5000000],![Coeff.rat (6539021) 1250000,Coeff.rat (3111191) 1000000,Coeff.rat (618087) 2500000,Coeff.rat (306371) 1250000,Coeff.rat (210457) 1250000],![Coeff.rat (875519) 250000,Coeff.rat (13328759) 10000000,Coeff.rat (46533411) 5000000,Coeff.rat (125177) 2500000,Coeff.rat (21606103) 10000000]]
    ![![Coeff.rat (19933413) 10000000,Coeff.rat (4641421) 2500000,Coeff.rat (4640559) 2000000,Coeff.rat (8070437) 5000000,Coeff.rat (2310921) 10000000],![Coeff.rat (1982057) 2000000,Coeff.rat (91809) 1000000,Coeff.rat (746987) 2000000,Coeff.rat (3515613) 625000,Coeff.rat (2188677) 10000000],![Coeff.rat (115715627) 10000000,Coeff.rat (23999683) 2000000,Coeff.rat (283537) 5000000,Coeff.rat (148853) 2000000,Coeff.rat (200317) 1250000],![Coeff.rat (15991863) 5000000,Coeff.rat (51460777) 10000000,Coeff.rat (537917) 10000000,Coeff.rat (12708849) 2500000,Coeff.rat (250157) 5000000]]
  left := bySign
    ![![Coeff.rat (167271) 80000,Coeff.rat (13190611) 10000000,Coeff.rat (31422897) 10000000,Coeff.rat (7214749) 5000000,Coeff.rat (232931) 1000000],![Coeff.rat (8373633) 2500000,Coeff.rat (31990629) 10000000,Coeff.rat (11883913) 2500000,Coeff.rat (149193) 1250000,Coeff.rat (163923) 625000],![Coeff.rat (119954849) 10000000,Coeff.rat (119998957) 10000000,Coeff.rat (37149) 400000,Coeff.rat (1851971) 10000000,Coeff.rat (269233) 1250000],![Coeff.rat (184113) 250000,Coeff.rat (1566057) 2000000,Coeff.rat (6408671) 5000000,Coeff.rat (501371) 1000000,Coeff.rat (109841) 400000]]
    ![![Coeff.rat (9834659) 5000000,Coeff.rat (6613721) 2500000,Coeff.rat (501009) 10000000,Coeff.rat (11889457) 5000000,Coeff.rat (9911127) 5000000],![Coeff.rat (832691) 250000,Coeff.rat (16696587) 10000000,Coeff.rat (9550677) 2000000,Coeff.rat (31743951) 10000000,Coeff.rat (13948053) 5000000],![Coeff.rat (25352511) 5000000,Coeff.rat (32344083) 10000000,Coeff.rat (254373) 5000000,Coeff.rat (31513) 625000,Coeff.rat (510699) 10000000],![Coeff.rat (512223) 312500,Coeff.rat (2141223) 1250000,Coeff.rat (33935523) 5000000,Coeff.rat (47440917) 10000000,Coeff.rat (48359287) 10000000]]
  B := bySign
    ![![0,Coeff.rat (121) 1250000,Coeff.rat (489) 10000000,Coeff.rat (911) 10000000,Coeff.rat (107737) 10000000],![0,Coeff.rat (14961) 5000000,Coeff.rat (251) 2500000,Coeff.rat (23577) 10000000,Coeff.rat (5089) 5000000],![0,Coeff.rat (12413) 10000000,Coeff.rat (429) 125000,Coeff.rat (2333) 400000,Coeff.rat (31081) 5000000],![0,Coeff.rat (93) 2500000,Coeff.rat (41) 1250000,Coeff.rat (91) 50000,Coeff.rat (10973) 1250000]]
    ![![0,Coeff.rat (4067) 5000000,Coeff.rat (189) 5000000,Coeff.rat (573) 10000000,Coeff.rat (6521) 625000],![0,Coeff.rat (2767) 10000000,Coeff.rat (71) 2000000,Coeff.rat (339) 10000000,Coeff.rat (23417) 2500000],![0,Coeff.rat (1071) 2000000,Coeff.rat (1647) 10000000,Coeff.rat (247) 250000,Coeff.rat (45137) 10000000],![0,Coeff.rat (107) 2000000,Coeff.rat (99) 2000000,Coeff.rat (143) 5000000,Coeff.rat (2561) 2500000]]
  E := bySign
    ![![Coeff.rat (85719) 10000000,Coeff.rat (101511) 10000000,Coeff.rat (437) 78125,Coeff.rat (999089) 10000000,Coeff.rat (558281) 10000000],![Coeff.rat (28573) 2500000,Coeff.rat (36153) 5000000,Coeff.rat (2287) 1000000,Coeff.rat (726761) 5000000,Coeff.rat (212811) 2000000],![Coeff.rat (71509) 10000000,Coeff.rat (315657) 5000000,Coeff.rat (967991) 2500000,Coeff.rat (275233) 10000000,Coeff.rat (489193) 1250000],![Coeff.rat (5513) 10000000,Coeff.rat (28321) 10000000,Coeff.rat (117) 10000000,Coeff.rat (44591) 1000000,Coeff.rat (6579) 400000]]
    ![![Coeff.rat (100199) 10000000,Coeff.rat (3689) 2000000,Coeff.rat (7651) 500000,Coeff.rat (712359) 10000000,Coeff.rat (32021) 500000],![Coeff.rat (15203) 1250000,Coeff.rat (19751) 5000000,Coeff.rat (19789) 625000,Coeff.rat (29) 2000000,Coeff.rat (311987) 10000000],![Coeff.rat (14487) 2500000,Coeff.rat (112681) 10000000,Coeff.rat (1586697) 2000000,Coeff.rat (9269979) 10000000,Coeff.rat (3493301) 10000000],![Coeff.rat (2573) 10000000,Coeff.rat (172573) 10000000,Coeff.rat (32313) 10000000,Coeff.rat (181) 2500000,Coeff.rat (16905361) 10000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (70928031) 10000000,Coeff.rat (5864579) 1000000],![Coeff.rat (89999253) 10000000,Coeff.rat (3599963) 400000],![Coeff.rat (44998877) 5000000,Coeff.rat (901) 5000000],![Coeff.rat (11249909) 1250000,Coeff.rat (10313) 5000000]]
    ![![Coeff.rat (74569929) 10000000,Coeff.rat (4908701) 5000000],![Coeff.rat (89998763) 10000000,Coeff.rat (89998651) 10000000],![Coeff.rat (56020951) 10000000,Coeff.rat (18) 78125],![Coeff.rat (2249959) 250000,Coeff.rat (89998293) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (4767727) 2500000,Coeff.rat (31352901) 10000000],![Coeff.rat (201) 10000000,Coeff.rat (67) 2000000],![Coeff.rat (513) 5000000,Coeff.rat (493) 2500000],![Coeff.rat (49) 2500000,Coeff.rat (169) 2500000]]
    ![![Coeff.rat (14849019) 10000000,Coeff.rat (40434353) 10000000],![Coeff.rat (443) 10000000,Coeff.rat (489) 10000000],![Coeff.rat (463) 5000000,Coeff.rat (283) 1000000],![Coeff.rat (249) 5000000,Coeff.rat (693) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (16794333) 2000000
  delta := Coeff.rat (8874853) 2500000
  scale := Coeff.rat (11076029) 10000000

def model27_3 := packModel frame27_3 schur27_3 curve27_3 bounds27

theorem squares27_3 : model27_3.Squares :=
  pack_squares good27_3 frame27_3_axes

def models27 : Fin 4 → Model := ![model27_0,model27_1,model27_2,model27_3]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.squares27_0
#print axioms KuramotoCore.Round12.SmallArc.squares27_1
#print axioms KuramotoCore.Round12.SmallArc.squares27_2
#print axioms KuramotoCore.Round12.SmallArc.squares27_3
