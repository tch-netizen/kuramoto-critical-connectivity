import SmallModelPack
import SmallSchur24

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open SmallSign

def bounds24 : Bounds where
  x0 := ![Coeff.rat (500000000000001) 500000000000000,Coeff.rat (259010222837501) 500000000000000,Coeff.rat (-476806558187499) 500000000000000,Coeff.rat (-162642289999999) 500000000000000]
  x1 := ![Coeff.rat (250677007468751) 500000000000000,Coeff.rat (478160573750001) 500000000000000,Coeff.rat (-226129550718749) 500000000000000,Coeff.rat (-412642289999999) 500000000000000]
  y1 := ![Coeff.rat (100000000261419) 200000000000000,Coeff.rat (43678857500001) 500000000000000,Coeff.rat (-499999997385813) 1000000000000000,Coeff.rat (1) 500000000000000]
  y3 := ![Coeff.rat (100000000261419) 200000000000000,Coeff.rat (1) 500000000000000,Coeff.rat (-499999997385813) 1000000000000000,Coeff.rat (43678857500001) 500000000000000]
  i1 := Coeff.rat (1045673835853543) 1000000000000000
  i3 := Coeff.rat (524321647232231) 500000000000000

def frame24_0 : Frame := ⟨Coeff.rat (9317077) 10000000,Coeff.rat (10682923) 10000000,![Coeff.rat (-83872) 9317077,Coeff.rat (-13398102) 9317077,Coeff.rat (-179797) 9317077,Coeff.rat (13565560) 9317077],![Coeff.rat (14486933) 10682923,Coeff.rat (-2656118) 10682923,Coeff.rat (-8573411) 10682923,Coeff.rat (-2656282) 10682923]⟩

theorem frame24_0_axes : frame24_0.axes=axes24_0 := by
  norm_num [frame24_0,Frame.axes,axes24_0]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve24_0 : Curve where
  right := bySign
    ![![Coeff.rat (19070571) 10000000,Coeff.rat (1542439) 1000000,Coeff.rat (193353) 125000,Coeff.rat (632291) 5000000,Coeff.rat (89683) 40000],![Coeff.rat (1115451) 500000,Coeff.rat (39420107) 10000000,Coeff.rat (389443) 62500,Coeff.rat (119939927) 10000000,Coeff.rat (51490857) 10000000],![Coeff.rat (15139809) 5000000,Coeff.rat (5634959) 5000000,Coeff.rat (2344569) 5000000,Coeff.rat (348941) 5000000,Coeff.rat (12892183) 10000000],![Coeff.rat (6938421) 2000000,Coeff.rat (4796611) 1250000,Coeff.rat (6131843) 1000000,Coeff.rat (79997) 400000,Coeff.rat (7873151) 5000000]]
    ![![Coeff.rat (19086733) 10000000,Coeff.rat (5164481) 2500000,Coeff.rat (219111) 80000,Coeff.rat (525987) 2500000,Coeff.rat (20552599) 10000000],![Coeff.rat (4492089) 5000000,Coeff.rat (2037939) 2000000,Coeff.rat (255701) 125000,Coeff.rat (371443) 1250000,Coeff.rat (1277797) 5000000],![Coeff.rat (13875363) 2000000,Coeff.rat (86848879) 10000000,Coeff.rat (1836421) 10000000,Coeff.rat (3404213) 10000000,Coeff.rat (2561047) 10000000],![Coeff.rat (2164821) 625000,Coeff.rat (14016859) 5000000,Coeff.rat (40853143) 10000000,Coeff.rat (12423841) 5000000,Coeff.rat (437633) 2000000]]
  left := bySign
    ![![Coeff.rat (1856389) 1000000,Coeff.rat (2180763) 1000000,Coeff.rat (10867443) 5000000,Coeff.rat (3024773) 2000000,Coeff.rat (1720941) 5000000],![Coeff.rat (6767617) 2000000,Coeff.rat (30156891) 10000000,Coeff.rat (3090157) 1000000,Coeff.rat (9520179) 2000000,Coeff.rat (14938949) 10000000],![Coeff.rat (68833063) 10000000,Coeff.rat (27509841) 5000000,Coeff.rat (677) 3200,Coeff.rat (1163587) 2000000,Coeff.rat (136379) 500000],![Coeff.rat (12173449) 10000000,Coeff.rat (239459) 2000000,Coeff.rat (16701617) 10000000,Coeff.rat (36590141) 10000000,Coeff.rat (2725511) 10000000]]
    ![![Coeff.rat (9275483) 5000000,Coeff.rat (7884923) 5000000,Coeff.rat (12841051) 10000000,Coeff.rat (20691) 200000,Coeff.rat (2734273) 500000],![Coeff.rat (34253951) 10000000,Coeff.rat (36510173) 10000000,Coeff.rat (11599067) 2000000,Coeff.rat (127057) 2500000,Coeff.rat (12220037) 10000000],![Coeff.rat (28169789) 10000000,Coeff.rat (2532969) 10000000,Coeff.rat (1203883) 312500,Coeff.rat (540897) 10000000,Coeff.rat (6516749) 5000000],![Coeff.rat (10054533) 5000000,Coeff.rat (14135041) 2500000,Coeff.rat (50043293) 10000000,Coeff.rat (2031107) 2000000,Coeff.rat (96919) 100000]]
  B := bySign
    ![![0,Coeff.rat (63) 2500000,Coeff.rat (33) 1000000,Coeff.rat (97) 2500000,Coeff.rat (21819) 10000000],![0,Coeff.rat (58607) 10000000,Coeff.rat (13) 2000000,Coeff.rat (89) 5000000,Coeff.rat (10363) 10000000],![0,Coeff.rat (239) 10000000,Coeff.rat (591) 625000,Coeff.rat (137147) 10000000,Coeff.rat (2529) 2500000],![0,Coeff.rat (163) 10000000,Coeff.rat (23) 10000000,Coeff.rat (11) 5000000,Coeff.rat (1251) 1250000]]
    ![![0,Coeff.rat (1) 2500000,Coeff.rat (9) 10000000,Coeff.rat (3) 500000,Coeff.rat (6869) 2500000],![0,Coeff.rat (33) 1000000,Coeff.rat (373) 5000000,Coeff.rat (13751) 2500000,Coeff.rat (10091) 10000000],![0,Coeff.rat (1436903) 5000000,Coeff.rat (27) 625000,Coeff.rat (3353) 625000,Coeff.rat (1) 1000],![0,Coeff.rat (5721) 10000000,Coeff.rat (377) 10000000,Coeff.rat (443) 10000000,Coeff.rat (2569) 2500000]]
  E := bySign
    ![![Coeff.rat (2511) 10000000,Coeff.rat (3) 1250000,Coeff.rat (31) 5000000,Coeff.rat (151) 10000000,Coeff.rat (51869) 5000000],![Coeff.rat (8839) 2500000,Coeff.rat (631) 2500000,Coeff.rat (50241) 5000000,Coeff.rat (3229) 400000,Coeff.rat (5488439) 5000000],![Coeff.rat (162361) 10000000,Coeff.rat (135813) 10000000,Coeff.rat (3704507) 5000000,Coeff.rat (1025613) 10000000,Coeff.rat (509167) 5000000],![Coeff.rat (29201) 10000000,Coeff.rat (26997) 10000000,Coeff.rat (15157) 400000,Coeff.rat (5023) 10000000,Coeff.rat (645373) 10000000]]
    ![![Coeff.rat (1) 4000,0,Coeff.rat (1) 10000000,Coeff.rat (9221) 2500000,Coeff.rat (118791) 10000000],![Coeff.rat (3761) 1000000,Coeff.rat (73559) 10000000,Coeff.rat (125643) 2500000,Coeff.rat (476839) 10000000,Coeff.rat (185573) 10000000],![Coeff.rat (29421) 2000000,Coeff.rat (83063) 10000000,Coeff.rat (603957) 10000000,Coeff.rat (2267) 6250,Coeff.rat (577259) 5000000],![Coeff.rat (38201) 10000000,Coeff.rat (53) 10000000,Coeff.rat (53) 5000000,Coeff.rat (1932109) 10000000,Coeff.rat (258933) 2500000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (5052687) 5000000,Coeff.rat (343) 5000000],![Coeff.rat (51) 10000000,Coeff.rat (63) 5000000],![Coeff.rat (859) 10000000,Coeff.rat (879) 10000000],![Coeff.rat (50109) 10000000,Coeff.rat (85169) 10000000]]
    ![![Coeff.rat (83979) 78125,Coeff.rat (13922489) 10000000],![Coeff.rat (1219541) 1250000,Coeff.rat (483) 10000000],![Coeff.rat (8749477) 10000000,Coeff.rat (7037) 2000000],![Coeff.rat (531) 10000000,Coeff.rat (97) 1250000]]
  eta1 := bySign
    ![![Coeff.rat (19) 1000000,Coeff.rat (269) 5000000],![Coeff.rat (1) 2000000,Coeff.rat (31) 10000000],![Coeff.rat (637) 10000000,Coeff.rat (661) 10000000],![Coeff.rat (3) 2000000,Coeff.rat (7) 1000000]]
    ![![Coeff.rat (3) 10000000,Coeff.rat (1) 625000],![Coeff.rat (279) 5000000,Coeff.rat (111) 2500000],![Coeff.rat (51) 10000000,Coeff.rat (3) 10000000],![Coeff.rat (101) 2500000,Coeff.rat (673) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (37166867) 5000000
  delta := Coeff.rat (825113) 200000
  scale := Coeff.rat (2499197) 2500000

def model24_0 := packModel frame24_0 schur24_0 curve24_0 bounds24

theorem squares24_0 : model24_0.Squares :=
  pack_squares good24_0 frame24_0_axes

def frame24_1 : Frame := ⟨Coeff.rat (1009451) 1000000,Coeff.rat (990549) 1000000,![Coeff.rat (1595671) 10094510,Coeff.rat (-14330577) 10094510,Coeff.rat (-281507) 10094510,Coeff.rat (653781) 531290],![Coeff.rat (4581019) 3301830,Coeff.rat (-51125) 220122,Coeff.rat (-457913) 550305,Coeff.rat (-14560) 47169]⟩

theorem frame24_1_axes : frame24_1.axes=axes24_1 := by
  norm_num [frame24_1,Frame.axes,axes24_1]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve24_1 : Curve where
  right := bySign
    ![![Coeff.rat (4337291) 2000000,Coeff.rat (19451431) 10000000,Coeff.rat (25938853) 10000000,Coeff.rat (1871) 31250,Coeff.rat (16401249) 10000000],![Coeff.rat (18831019) 5000000,Coeff.rat (21665389) 10000000,Coeff.rat (2911299) 500000,Coeff.rat (29999771) 2500000,Coeff.rat (76006) 15625],![Coeff.rat (8439651) 5000000,Coeff.rat (14419699) 5000000,Coeff.rat (500537) 10000000,Coeff.rat (126261) 2500000,Coeff.rat (5810319) 5000000],![Coeff.rat (2794571) 625000,Coeff.rat (370018) 78125,Coeff.rat (62388623) 10000000,Coeff.rat (15348321) 5000000,Coeff.rat (14629263) 10000000]]
    ![![Coeff.rat (355211) 156250,Coeff.rat (2039757) 1000000,Coeff.rat (5693997) 2000000,Coeff.rat (1255163) 5000000,Coeff.rat (62581) 1250000],![Coeff.rat (18210191) 10000000,Coeff.rat (17829351) 5000000,Coeff.rat (2913883) 10000000,Coeff.rat (2049921) 10000000,Coeff.rat (1464771) 5000000],![Coeff.rat (5496279) 1000000,Coeff.rat (35586399) 5000000,Coeff.rat (173197) 1250000,Coeff.rat (4358231) 10000000,Coeff.rat (1249583) 5000000],![Coeff.rat (40584777) 10000000,Coeff.rat (44530653) 10000000,Coeff.rat (788101) 10000000,Coeff.rat (4075839) 5000000,Coeff.rat (497451) 2000000]]
  left := bySign
    ![![Coeff.rat (15103699) 10000000,Coeff.rat (16511957) 10000000,Coeff.rat (23340343) 10000000,Coeff.rat (3313) 25000,Coeff.rat (1777671) 10000000],![Coeff.rat (25808679) 10000000,Coeff.rat (29981967) 10000000,Coeff.rat (17025091) 10000000,Coeff.rat (1139169) 200000,Coeff.rat (513807) 5000000],![Coeff.rat (544913) 156250,Coeff.rat (38313661) 10000000,Coeff.rat (699091) 10000000,Coeff.rat (197391) 1250000,Coeff.rat (1437917) 5000000],![Coeff.rat (14121053) 10000000,Coeff.rat (304343) 2000000,Coeff.rat (7639407) 5000000,Coeff.rat (50919959) 10000000,Coeff.rat (608479) 2500000]]
    ![![Coeff.rat (13697583) 10000000,Coeff.rat (6220219) 5000000,Coeff.rat (5497601) 5000000,Coeff.rat (125037) 2500000,Coeff.rat (20734507) 10000000],![Coeff.rat (2708591) 1000000,Coeff.rat (6792263) 2000000,Coeff.rat (999953) 2000000,Coeff.rat (145129) 2500000,Coeff.rat (17713477) 10000000],![Coeff.rat (11802013) 5000000,Coeff.rat (542551) 5000000,Coeff.rat (46585001) 10000000,Coeff.rat (40601379) 10000000,Coeff.rat (13888997) 10000000],![Coeff.rat (32739709) 10000000,Coeff.rat (5376237) 2000000,Coeff.rat (300927) 5000000,Coeff.rat (27361) 500000,Coeff.rat (76996) 78125]]
  B := bySign
    ![![0,Coeff.rat (17) 500000,Coeff.rat (341) 10000000,Coeff.rat (20391) 10000000,Coeff.rat (10293) 10000000],![0,Coeff.rat (6401) 2000000,Coeff.rat (71) 10000000,Coeff.rat (57) 2500000,Coeff.rat (163) 156250],![0,Coeff.rat (7) 312500,Coeff.rat (47) 2000000,Coeff.rat (25029) 10000000,Coeff.rat (2533) 2500000],![0,Coeff.rat (9) 5000000,Coeff.rat (3) 625000,Coeff.rat (9) 2000000,Coeff.rat (2003) 2000000]]
    ![![0,Coeff.rat (47951) 5000000,Coeff.rat (1) 200000,Coeff.rat (183) 10000000,Coeff.rat (2603) 2500000],![0,Coeff.rat (247) 10000000,Coeff.rat (31) 1000000,Coeff.rat (34943) 10000000,Coeff.rat (101) 100000],![0,Coeff.rat (46893) 5000000,Coeff.rat (23) 1000000,Coeff.rat (10139) 5000000,Coeff.rat (2501) 2500000],![0,Coeff.rat (3709) 5000000,Coeff.rat (489) 10000000,Coeff.rat (6033) 2000000,Coeff.rat (2537) 2500000]]
  E := bySign
    ![![Coeff.rat (3579) 1250000,Coeff.rat (23) 2000000,Coeff.rat (105557) 10000000,Coeff.rat (269259) 2500000,Coeff.rat (15343) 10000000],![Coeff.rat (14723) 5000000,Coeff.rat (67211) 5000000,Coeff.rat (1) 2000000,Coeff.rat (19) 10000000,Coeff.rat (151231) 1250000],![Coeff.rat (164839) 10000000,Coeff.rat (124981) 2500000,Coeff.rat (4035697) 10000000,Coeff.rat (7923267) 10000000,Coeff.rat (56977) 2500000],![Coeff.rat (221507) 10000000,Coeff.rat (7327) 125000,Coeff.rat (207987) 5000000,Coeff.rat (463277) 2500000,Coeff.rat (221547) 2500000]]
    ![![Coeff.rat (23839) 10000000,Coeff.rat (6753) 2500000,Coeff.rat (1) 2500000,Coeff.rat (7) 5000000,Coeff.rat (280651) 1000000],![Coeff.rat (3713) 1000000,Coeff.rat (5733) 5000000,Coeff.rat (416273) 1250000,Coeff.rat (56091) 78125,Coeff.rat (151833) 10000000],![Coeff.rat (75457) 5000000,Coeff.rat (1047) 500000,Coeff.rat (82211) 5000000,Coeff.rat (482621) 2000000,Coeff.rat (89609) 1250000],![Coeff.rat (221593) 10000000,Coeff.rat (36213) 5000000,Coeff.rat (7795411) 10000000,Coeff.rat (18247) 250000,Coeff.rat (53099) 625000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (437) 2000000,Coeff.rat (999) 2000000],![Coeff.rat (69777) 10000000,Coeff.rat (1569) 5000000],![Coeff.rat (1571) 10000000,Coeff.rat (709) 10000000],![Coeff.rat (25273) 5000000,Coeff.rat (99083) 10000000]]
    ![![Coeff.rat (181) 10000000,Coeff.rat (23) 250000],![Coeff.rat (15497) 10000000,Coeff.rat (2871) 2500000],![Coeff.rat (15193) 10000000,Coeff.rat (6181) 2500000],![Coeff.rat (559) 5000000,Coeff.rat (991) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (2151) 1250000,Coeff.rat (651) 500000],![Coeff.rat (41193) 10000000,Coeff.rat (53) 250000],![Coeff.rat (521) 10000000,Coeff.rat (547) 10000000],![Coeff.rat (11) 10000000,Coeff.rat (23) 5000000]]
    ![![Coeff.rat (169) 5000000,Coeff.rat (247) 2500000],![Coeff.rat (8549) 10000000,Coeff.rat (3021) 5000000],![Coeff.rat (9659) 2500000,Coeff.rat (30051) 5000000],![Coeff.rat (173) 2500000,Coeff.rat (823) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (14231693) 1250000
  delta := Coeff.rat (100451) 1250000
  scale := Coeff.rat (10687441) 10000000

def model24_1 := packModel frame24_1 schur24_1 curve24_1 bounds24

theorem squares24_1 : model24_1.Squares :=
  pack_squares good24_1 frame24_1_axes

def frame24_2 : Frame := starFrame

theorem frame24_2_axes : frame24_2.axes=axes24_2 := starFrame_axes

def curve24_2 : Curve where
  right := bySign
    ![![starFlat,Coeff.rat (16495707) 10000000,Coeff.rat (7654721) 5000000,Coeff.rat (2139739) 2000000,Coeff.rat (4518279) 2500000],![Coeff.rat (107) 50,Coeff.rat (10730597) 2000000,Coeff.rat (43374797) 10000000,Coeff.rat (244407) 50000,Coeff.rat (47748831) 10000000],![Coeff.rat (7) 1,Coeff.rat (582889) 10000000,Coeff.rat (226601) 312500,Coeff.rat (14333) 250000,Coeff.rat (20949) 312500],![starSteep,Coeff.rat (7825539) 2000000,Coeff.rat (18957819) 5000000,Coeff.rat (3863701) 1250000,Coeff.rat (22236867) 10000000]]
    ![![starFlat,Coeff.rat (5029421) 2500000,Coeff.rat (9674897) 5000000,Coeff.rat (9080681) 5000000,Coeff.rat (1362509) 5000000],![Coeff.rat (6) 5,Coeff.rat (9482869) 10000000,Coeff.rat (16066847) 10000000,Coeff.rat (809531) 5000000,Coeff.rat (952771) 5000000],![Coeff.rat (7) 1,Coeff.rat (119767939) 10000000,Coeff.rat (119833729) 10000000,Coeff.rat (307919) 5000000,Coeff.rat (80571) 312500],![starSteep,Coeff.rat (1069) 320,Coeff.rat (8341753) 2000000,Coeff.rat (26793847) 10000000,Coeff.rat (546623) 5000000]]
  left := bySign
    ![![starFlat,Coeff.rat (20058301) 10000000,Coeff.rat (9669699) 5000000,Coeff.rat (9253397) 5000000,Coeff.rat (593471) 2000000],![starSteep,Coeff.rat (208047) 62500,Coeff.rat (1624179) 400000,Coeff.rat (3383287) 1000000,Coeff.rat (1421279) 500000],![Coeff.rat (7) 1,Coeff.rat (92862917) 10000000,Coeff.rat (50603) 1000000,Coeff.rat (125451) 2500000,Coeff.rat (3392199) 10000000],![Coeff.rat (6) 5,Coeff.rat (7162737) 10000000,Coeff.rat (15973613) 10000000,Coeff.rat (38189) 200000,Coeff.rat (1980393) 10000000]]
    ![![starFlat,Coeff.rat (16404007) 10000000,Coeff.rat (14932231) 10000000,Coeff.rat (5280119) 5000000,Coeff.rat (10513463) 5000000],![starSteep,Coeff.rat (38889521) 10000000,Coeff.rat (2072381) 500000,Coeff.rat (519877) 10000000,Coeff.rat (8163669) 5000000],![Coeff.rat (7) 1,Coeff.rat (250023) 5000000,Coeff.rat (100013) 2000000,Coeff.rat (27756841) 10000000,Coeff.rat (280039) 5000000],![Coeff.rat (107) 50,Coeff.rat (14003009) 2500000,Coeff.rat (25407773) 5000000,Coeff.rat (4732321) 5000000,Coeff.rat (14820703) 10000000]]
  B := bySign
    ![![0,Coeff.rat (42287) 2500000,Coeff.rat (671) 10000000,Coeff.rat (641) 10000000,Coeff.rat (5187) 5000000],![0,Coeff.rat (429011) 1250000,Coeff.rat (347) 10000000,Coeff.rat (597) 10000000,Coeff.rat (10259) 10000000],![0,Coeff.rat (933) 10000000,Coeff.rat (113) 1000000,Coeff.rat (107) 1250000,Coeff.rat (6779) 400000],![0,Coeff.rat (4339289) 10000000,Coeff.rat (14641) 10000000,Coeff.rat (11369) 2000000,Coeff.rat (10001) 10000000]]
    ![![0,Coeff.rat (82423) 10000000,Coeff.rat (1) 100000,Coeff.rat (211) 10000000,Coeff.rat (2021) 2000000],![0,Coeff.rat (4164833) 10000000,Coeff.rat (6299) 5000000,Coeff.rat (51629) 10000000,Coeff.rat (10393) 10000000],![0,Coeff.rat (1) 312500,Coeff.rat (23) 5000000,Coeff.rat (181) 1250000,Coeff.rat (22253) 2000000],![0,Coeff.rat (1721833) 5000000,Coeff.rat (113) 2500000,Coeff.rat (123) 2500000,Coeff.rat (4163) 1000000]]
  E := bySign
    ![![Coeff.rat (223) 5000000,Coeff.rat (131) 2000000,Coeff.rat (3281) 400000,Coeff.rat (397) 10000000,Coeff.rat (4277) 156250],![Coeff.rat (228903) 2500000,Coeff.rat (1649) 1000000,Coeff.rat (369) 250000,Coeff.rat (6624393) 10000000,Coeff.rat (395509) 5000000],![Coeff.rat (2534687) 10000000,Coeff.rat (2299493) 5000000,Coeff.rat (5183) 2500000,Coeff.rat (11980191) 10000000,Coeff.rat (296799) 2000000],![Coeff.rat (3481) 10000000,Coeff.rat (1171933) 10000000,Coeff.rat (6111) 2000000,Coeff.rat (20797) 2500000,Coeff.rat (44369) 2000000]]
    ![![Coeff.rat (139) 10000000,Coeff.rat (139) 5000000,Coeff.rat (687) 2500000,Coeff.rat (110649) 10000000,Coeff.rat (39567) 1000000],![Coeff.rat (4587) 5000000,Coeff.rat (190669) 1250000,Coeff.rat (3241) 1250000,Coeff.rat (91477) 10000000,Coeff.rat (128547) 10000000],![Coeff.rat (825811) 5000000,Coeff.rat (247627) 625000,Coeff.rat (1) 2500000,Coeff.rat (7) 5000000,Coeff.rat (84813) 400000],![Coeff.rat (26041) 400000,Coeff.rat (13417) 5000000,Coeff.rat (5675053) 10000000,Coeff.rat (14247) 10000000,Coeff.rat (1280399) 5000000]]
  taper := ![true,true,false,true]
  eta0 := bySign
    ![![Coeff.rat (713) 5000000,Coeff.rat (261) 1000000],![Coeff.rat (63) 312500,Coeff.rat (61) 625000],![Coeff.rat (189) 2500000,Coeff.rat (1029) 10000000],![Coeff.rat (121) 2500000,Coeff.rat (24797157) 5000000]]
    ![![Coeff.rat (11) 2500000,Coeff.rat (29777877) 10000000],![Coeff.rat (169) 1000000,Coeff.rat (439) 5000000],![Coeff.rat (29) 10000000,Coeff.rat (31) 5000000],![Coeff.rat (883) 10000000,Coeff.rat (987) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (37) 250000,Coeff.rat (5977) 10000000],![Coeff.rat (37) 5000000,Coeff.rat (211) 5000000],![Coeff.rat (189) 2500000,Coeff.rat (1001) 10000000],![Coeff.rat (1) 400000,Coeff.rat (23) 10000000]]
    ![![Coeff.rat (9) 2000000,Coeff.rat (111) 10000000],![Coeff.rat (147) 2500000,Coeff.rat (877) 10000000],![Coeff.rat (29) 10000000,Coeff.rat (31) 5000000],![Coeff.rat (791) 10000000,Coeff.rat (493) 5000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,Coeff.rat (47) 50,0,0]
  add3 := bySign
    ![0,0,0,Coeff.rat (47) 50]
    ![0,0,0,0]
  beta := Coeff.rat (40306713) 5000000
  delta := Coeff.rat (40669807) 10000000
  scale := Coeff.rat (1) 1

def model24_2 := packModel frame24_2 schur24_2 curve24_2 bounds24

theorem squares24_2 : model24_2.Squares :=
  pack_squares good24_2 frame24_2_axes

def frame24_3 : Frame := ⟨Coeff.rat (62471) 62500,Coeff.rat (62529) 62500,![Coeff.rat (44981) 4997680,Coeff.rat (-4951007) 4997680,Coeff.rat (-231881) 9995360,Coeff.rat (9902017) 9995360],![Coeff.rat (2626589) 2501160,Coeff.rat (-58163) 1000464,Coeff.rat (-316838) 312645,Coeff.rat (-145399) 2501160]⟩

theorem frame24_3_axes : frame24_3.axes=axes24_3 := by
  norm_num [frame24_3,Frame.axes,axes24_3]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve24_3 : Curve where
  right := bySign
    ![![Coeff.rat (14532071) 10000000,Coeff.rat (24609737) 10000000,Coeff.rat (308371) 5000000,Coeff.rat (295629) 5000000,Coeff.rat (7069119) 5000000],![Coeff.rat (29660113) 10000000,Coeff.rat (105342) 78125,Coeff.rat (14117179) 2500000,Coeff.rat (529339) 10000000,Coeff.rat (1258537) 625000],![Coeff.rat (8678367) 5000000,Coeff.rat (6029213) 2500000,Coeff.rat (541229) 10000000,Coeff.rat (13997) 250000,Coeff.rat (1916737) 1250000],![Coeff.rat (11071511) 5000000,Coeff.rat (7064599) 2000000,Coeff.rat (561509) 10000000,Coeff.rat (20299) 400000,Coeff.rat (884799) 400000]]
    ![![Coeff.rat (26533837) 10000000,Coeff.rat (5318431) 2500000,Coeff.rat (740869) 625000,Coeff.rat (766437) 5000000,Coeff.rat (2206423) 10000000],![Coeff.rat (8839659) 5000000,Coeff.rat (2567247) 1250000,Coeff.rat (11891281) 10000000,Coeff.rat (1588987) 5000000,Coeff.rat (2183301) 10000000],![Coeff.rat (5005551) 2500000,Coeff.rat (25127417) 10000000,Coeff.rat (22579327) 10000000,Coeff.rat (9833) 62500,Coeff.rat (752503) 2500000],![Coeff.rat (16727837) 10000000,Coeff.rat (12196453) 5000000,Coeff.rat (8753531) 10000000,Coeff.rat (141247) 625000,Coeff.rat (1778771) 10000000]]
  left := bySign
    ![![Coeff.rat (4764289) 2000000,Coeff.rat (30115683) 10000000,Coeff.rat (1532761) 10000000,Coeff.rat (4130911) 10000000,Coeff.rat (2059657) 10000000],![Coeff.rat (7382403) 5000000,Coeff.rat (5546413) 2000000,Coeff.rat (5081871) 5000000,Coeff.rat (838693) 10000000,Coeff.rat (48923) 200000],![Coeff.rat (24706643) 10000000,Coeff.rat (35855337) 10000000,Coeff.rat (919803) 10000000,Coeff.rat (396243) 2000000,Coeff.rat (2167341) 10000000],![Coeff.rat (1324643) 625000,Coeff.rat (3660671) 2500000,Coeff.rat (15739591) 5000000,Coeff.rat (250007) 5000000,Coeff.rat (92893) 400000]]
    ![![Coeff.rat (2249691) 1250000,Coeff.rat (20786643) 10000000,Coeff.rat (125339) 2500000,Coeff.rat (522757) 10000000,Coeff.rat (8780703) 5000000],![Coeff.rat (6732583) 2500000,Coeff.rat (24477819) 10000000,Coeff.rat (268291) 5000000,Coeff.rat (553623) 10000000,Coeff.rat (712303) 400000],![Coeff.rat (14910311) 10000000,Coeff.rat (9890187) 5000000,Coeff.rat (2911161) 2500000,Coeff.rat (608213) 10000000,Coeff.rat (1080303) 625000],![Coeff.rat (24061383) 10000000,Coeff.rat (4247081) 1250000,Coeff.rat (144383) 2500000,Coeff.rat (279921) 5000000,Coeff.rat (3175517) 2000000]]
  B := bySign
    ![![0,Coeff.rat (409) 10000000,Coeff.rat (2067) 1250000,Coeff.rat (44617) 5000000,Coeff.rat (511) 500000],![0,Coeff.rat (11) 1000000,Coeff.rat (151) 10000000,Coeff.rat (3) 125000,Coeff.rat (20679) 10000000],![0,Coeff.rat (119) 5000000,Coeff.rat (141) 5000000,Coeff.rat (18127) 5000000,Coeff.rat (10153) 10000000],![0,Coeff.rat (3) 1250000,Coeff.rat (3) 2500000,Coeff.rat (7) 5000000,Coeff.rat (10003) 10000000]]
    ![![0,Coeff.rat (103) 10000000,Coeff.rat (149) 10000000,Coeff.rat (1581) 500000,Coeff.rat (2537) 2500000],![0,Coeff.rat (119) 5000000,Coeff.rat (183) 5000000,Coeff.rat (82403) 10000000,Coeff.rat (10129) 10000000],![0,Coeff.rat (61) 10000000,Coeff.rat (149) 5000000,Coeff.rat (27361) 10000000,Coeff.rat (5017) 5000000],![0,Coeff.rat (1) 25000,Coeff.rat (631) 10000000,Coeff.rat (50913) 10000000,Coeff.rat (16) 15625]]
  E := bySign
    ![![Coeff.rat (31) 15625,Coeff.rat (131) 1250000,Coeff.rat (624341) 1000000,Coeff.rat (31181) 1000000,Coeff.rat (56137) 2000000],![Coeff.rat (133237) 10000000,Coeff.rat (2001) 125000,Coeff.rat (121723) 5000000,Coeff.rat (207821) 10000000,Coeff.rat (191099) 10000000],![Coeff.rat (14297) 10000000,Coeff.rat (7679) 5000000,Coeff.rat (1558839) 5000000,Coeff.rat (60193) 156250,Coeff.rat (134397) 10000000],![Coeff.rat (156957) 10000000,Coeff.rat (37799) 5000000,Coeff.rat (1133161) 10000000,Coeff.rat (2627951) 10000000,Coeff.rat (259563) 5000000]]
    ![![Coeff.rat (6919) 5000000,Coeff.rat (3589) 10000000,Coeff.rat (5435043) 10000000,Coeff.rat (1296901) 10000000,Coeff.rat (551517) 10000000],![Coeff.rat (137943) 10000000,Coeff.rat (1) 200000,Coeff.rat (4979107) 10000000,Coeff.rat (18163) 1000000,Coeff.rat (208547) 10000000],![Coeff.rat (30007) 10000000,Coeff.rat (66823) 10000000,Coeff.rat (81549) 5000000,Coeff.rat (28387) 1000000,Coeff.rat (89881) 2500000],![Coeff.rat (136497) 10000000,Coeff.rat (6331) 1000000,Coeff.rat (2212177) 10000000,Coeff.rat (122701) 10000000,Coeff.rat (93563) 5000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (3877) 5000000,Coeff.rat (427) 5000000],![Coeff.rat (441) 5000000,Coeff.rat (49) 500000],![Coeff.rat (217) 10000000,Coeff.rat (357) 10000000],![Coeff.rat (1) 500000,Coeff.rat (1) 625000]]
    ![![Coeff.rat (9) 100000,Coeff.rat (179) 2000000],![Coeff.rat (33) 2000000,Coeff.rat (383) 10000000],![Coeff.rat (439) 1000000,Coeff.rat (37) 1250000],![Coeff.rat (227) 2000000,Coeff.rat (429) 5000000]]
  eta1 := bySign
    ![![Coeff.rat (627) 10000000,Coeff.rat (29) 400000],![Coeff.rat (93) 5000000,Coeff.rat (347) 10000000],![Coeff.rat (27) 1250000,Coeff.rat (357) 10000000],![Coeff.rat (1) 500000,Coeff.rat (1) 625000]]
    ![![Coeff.rat (821) 10000000,Coeff.rat (161) 2000000],![Coeff.rat (33) 2000000,Coeff.rat (83) 2500000],![Coeff.rat (4987) 5000000,Coeff.rat (339) 10000000],![Coeff.rat (413) 5000000,Coeff.rat (397) 5000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (1491771) 5000000
  delta := Coeff.rat (6971) 10000000
  scale := Coeff.rat (11854933) 10000000

def model24_3 := packModel frame24_3 schur24_3 curve24_3 bounds24

theorem squares24_3 : model24_3.Squares :=
  pack_squares good24_3 frame24_3_axes

def models24 : Fin 4 → Model := ![model24_0,model24_1,model24_2,model24_3]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.squares24_0
#print axioms KuramotoCore.Round12.SmallArc.squares24_1
#print axioms KuramotoCore.Round12.SmallArc.squares24_2
#print axioms KuramotoCore.Round12.SmallArc.squares24_3
