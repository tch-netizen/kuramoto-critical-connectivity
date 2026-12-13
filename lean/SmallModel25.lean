import SmallModelPack
import SmallSchur25

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open SmallSign

def bounds25 : Bounds where
  x0 := ![Coeff.rat (502708029875001) 500000000000000,Coeff.rat (259010222837501) 500000000000000,Coeff.rat (-476806558187499) 500000000000000,Coeff.rat (-153164189187499) 500000000000000]
  x1 := ![Coeff.rat (251354014937501) 500000000000000,Coeff.rat (953775160916669) 1000000000000000,Coeff.rat (-226129550718749) 500000000000000,Coeff.rat (-404518204124999) 500000000000000]
  y1 := ![Coeff.rat (125000000606093) 250000000000000,Coeff.rat (48830446901263) 500000000000000,Coeff.rat (-499999995151259) 1000000000000000,Coeff.rat (1) 500000000000000]
  y3 := ![Coeff.rat (125000000606093) 250000000000000,Coeff.rat (1) 500000000000000,Coeff.rat (-499999995151259) 1000000000000000,Coeff.rat (48830446901263) 500000000000000]
  i1 := Coeff.rat (1042897358008759) 1000000000000000
  i3 := Coeff.rat (524321647232231) 500000000000000

def frame25_0 : Frame := ⟨Coeff.rat (9433157) 10000000,Coeff.rat (10566843) 10000000,![Coeff.rat (-4415) 9433157,Coeff.rat (-13530595) 9433157,Coeff.rat (27035) 9433157,Coeff.rat (13538423) 9433157],![Coeff.rat (14488349) 10566843,Coeff.rat (-2811530) 10566843,Coeff.rat (-9797177) 10566843,Coeff.rat (-866540) 3522281]⟩

theorem frame25_0_axes : frame25_0.axes=axes25_0 := by
  norm_num [frame25_0,Frame.axes,axes25_0]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve25_0 : Curve where
  right := bySign
    ![![Coeff.rat (18085049) 10000000,Coeff.rat (14684161) 10000000,Coeff.rat (1271209) 1000000,Coeff.rat (48683) 125000,Coeff.rat (267183) 62500],![Coeff.rat (5129137) 2500000,Coeff.rat (53111587) 10000000,Coeff.rat (1230547) 200000,Coeff.rat (43321353) 10000000,Coeff.rat (12305203) 2500000],![Coeff.rat (870927) 250000,Coeff.rat (7817) 156250,Coeff.rat (17325549) 10000000,Coeff.rat (68841) 78125,Coeff.rat (6661081) 10000000],![Coeff.rat (18134613) 5000000,Coeff.rat (40592889) 10000000,Coeff.rat (65876981) 10000000,Coeff.rat (280907) 5000000,Coeff.rat (13000839) 10000000]]
    ![![Coeff.rat (9064591) 5000000,Coeff.rat (20922403) 10000000,Coeff.rat (4420811) 2000000,Coeff.rat (2548167) 2000000,Coeff.rat (2148437) 10000000],![Coeff.rat (339673) 500000,Coeff.rat (8245603) 10000000,Coeff.rat (4921693) 10000000,Coeff.rat (3578761) 2500000,Coeff.rat (2842691) 10000000],![Coeff.rat (51581337) 5000000,Coeff.rat (56227763) 5000000,Coeff.rat (295233) 2000000,Coeff.rat (4482837) 10000000,Coeff.rat (3062261) 10000000],![Coeff.rat (36228447) 10000000,Coeff.rat (28597533) 10000000,Coeff.rat (19982853) 5000000,Coeff.rat (22676593) 5000000,Coeff.rat (670113) 10000000]]
  left := bySign
    ![![Coeff.rat (448303) 250000,Coeff.rat (21434821) 10000000,Coeff.rat (21159889) 10000000,Coeff.rat (6664651) 5000000,Coeff.rat (1178461) 10000000],![Coeff.rat (1407471) 400000,Coeff.rat (29581937) 10000000,Coeff.rat (7173349) 2000000,Coeff.rat (47128243) 10000000,Coeff.rat (306529) 500000],![Coeff.rat (20159621) 2000000,Coeff.rat (29325647) 2500000,Coeff.rat (62587) 1250000,Coeff.rat (125299) 2500000,Coeff.rat (1323429) 5000000],![Coeff.rat (3278219) 5000000,Coeff.rat (7017433) 10000000,Coeff.rat (5535687) 10000000,Coeff.rat (18349719) 10000000,Coeff.rat (826613) 2500000]]
    ![![Coeff.rat (4477493) 2500000,Coeff.rat (7611047) 5000000,Coeff.rat (274923) 250000,Coeff.rat (2237237) 2500000,Coeff.rat (21173647) 10000000],![Coeff.rat (7059277) 2000000,Coeff.rat (41514749) 10000000,Coeff.rat (11940259) 2000000,Coeff.rat (104757) 2000000,Coeff.rat (2802361) 2000000],![Coeff.rat (33382831) 10000000,Coeff.rat (250129) 5000000,Coeff.rat (6414067) 2500000,Coeff.rat (604341) 10000000,Coeff.rat (6828379) 10000000],![Coeff.rat (19415457) 10000000,Coeff.rat (14484911) 2500000,Coeff.rat (39312653) 5000000,Coeff.rat (36537013) 10000000,Coeff.rat (1999023) 1250000]]
  B := bySign
    ![![0,Coeff.rat (13777) 5000000,Coeff.rat (3) 5000000,Coeff.rat (1) 1000000,Coeff.rat (201) 200000],![0,Coeff.rat (57617) 2500000,Coeff.rat (17) 10000000,Coeff.rat (7) 2500000,Coeff.rat (79) 78125],![0,Coeff.rat (277) 10000000,Coeff.rat (49) 2000000,Coeff.rat (39) 1250000,Coeff.rat (81) 78125],![0,Coeff.rat (203671) 5000000,Coeff.rat (117) 5000000,Coeff.rat (51) 2000000,Coeff.rat (1263) 1250000]]
    ![![0,Coeff.rat (95741) 5000000,Coeff.rat (3) 5000000,Coeff.rat (3) 2500000,Coeff.rat (10067) 10000000],![0,Coeff.rat (241739) 2500000,Coeff.rat (37) 2000000,Coeff.rat (4863) 10000000,Coeff.rat (10113) 10000000],![0,Coeff.rat (278859) 200000,Coeff.rat (25861) 10000000,Coeff.rat (58807) 5000000,Coeff.rat (5049) 5000000],![0,Coeff.rat (971) 2000000,Coeff.rat (13) 10000000,Coeff.rat (47) 10000000,Coeff.rat (63) 62500]]
  E := bySign
    ![![Coeff.rat (6327) 2500000,Coeff.rat (3663) 2500000,Coeff.rat (1813) 2000000,Coeff.rat (1) 2000000,Coeff.rat (125963) 1250000],![Coeff.rat (2029) 312500,Coeff.rat (47983) 10000000,Coeff.rat (81153) 10000000,Coeff.rat (1107) 10000000,Coeff.rat (2057793) 5000000],![Coeff.rat (59681) 5000000,Coeff.rat (1) 156250,Coeff.rat (123) 2000000,Coeff.rat (16136691) 10000000,Coeff.rat (262807) 2000000],![Coeff.rat (21377) 10000000,Coeff.rat (5159) 10000000,Coeff.rat (35283) 2500000,Coeff.rat (43129) 5000000,Coeff.rat (164281) 5000000]]
    ![![Coeff.rat (4157) 2000000,Coeff.rat (9017) 5000000,Coeff.rat (581) 1000000,Coeff.rat (9) 2500000,Coeff.rat (333539) 5000000],![Coeff.rat (63897) 10000000,Coeff.rat (22569) 5000000,Coeff.rat (200111) 10000000,Coeff.rat (236893) 10000000,Coeff.rat (364583) 5000000],![Coeff.rat (17889) 2000000,Coeff.rat (787) 62500,Coeff.rat (55769) 625000,Coeff.rat (379013) 1000000,Coeff.rat (293949) 2500000],![Coeff.rat (4311) 2000000,Coeff.rat (28881) 10000000,Coeff.rat (34943) 10000000,Coeff.rat (82233) 5000000,Coeff.rat (818141) 2000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (6392521) 2000000,Coeff.rat (7425049) 10000000],![Coeff.rat (6165851) 1250000,Coeff.rat (271) 5000000],![Coeff.rat (89998993) 10000000,Coeff.rat (4877) 10000000],![Coeff.rat (4119411) 1000000,Coeff.rat (65651) 5000000]]
    ![![Coeff.rat (7668313) 2500000,Coeff.rat (84107) 5000000],![Coeff.rat (52970867) 10000000,Coeff.rat (44999727) 5000000],![Coeff.rat (44999433) 5000000,Coeff.rat (6107) 2500000],![Coeff.rat (10323121) 2500000,Coeff.rat (62877) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (1) 5000000,Coeff.rat (1) 1250000],![Coeff.rat (3) 10000000,Coeff.rat (1) 500000],![Coeff.rat (17) 625000,Coeff.rat (287) 5000000],![Coeff.rat (37) 10000000,Coeff.rat (113) 5000000]]
    ![![Coeff.rat (1) 1250000,Coeff.rat (13) 10000000],![Coeff.rat (11) 10000000,Coeff.rat (67) 10000000],![Coeff.rat (179) 10000000,Coeff.rat (31) 625000],![Coeff.rat (1) 5000000,Coeff.rat (7) 5000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (80868599) 10000000
  delta := Coeff.rat (9967243) 2500000
  scale := Coeff.rat (4872777) 5000000

def model25_0 := packModel frame25_0 schur25_0 curve25_0 bounds25

theorem squares25_0 : model25_0.Squares :=
  pack_squares good25_0 frame25_0_axes

def frame25_1 : Frame := ⟨Coeff.rat (1268801) 1250000,Coeff.rat (1231199) 1250000,![Coeff.rat (439233) 2537602,Coeff.rat (-7202809) 5075204,Coeff.rat (-183071) 10150408,Coeff.rat (6816837) 5075204],![Coeff.rat (3406321) 2462398,Coeff.rat (-312617) 1231199,Coeff.rat (-1089014) 1231199,Coeff.rat (-3252179) 9849592]⟩

theorem frame25_1_axes : frame25_1.axes=axes25_1 := by
  norm_num [frame25_1,Frame.axes,axes25_1]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve25_1 : Curve where
  right := bySign
    ![![Coeff.rat (19741537) 10000000,Coeff.rat (20181607) 10000000,Coeff.rat (11258593) 5000000,Coeff.rat (83433) 1250000,Coeff.rat (1739301) 1000000],![Coeff.rat (3541459) 1000000,Coeff.rat (6721827) 2000000,Coeff.rat (82285647) 10000000,Coeff.rat (12810503) 5000000,Coeff.rat (17506299) 10000000],![Coeff.rat (10531163) 10000000,Coeff.rat (12792911) 10000000,Coeff.rat (8837909) 5000000,Coeff.rat (569521) 10000000,Coeff.rat (9531037) 10000000],![Coeff.rat (9868093) 2000000,Coeff.rat (56367781) 10000000,Coeff.rat (79676153) 10000000,Coeff.rat (290501) 5000000,Coeff.rat (9977413) 10000000]]
    ![![Coeff.rat (10656311) 5000000,Coeff.rat (5490777) 2500000,Coeff.rat (21575387) 10000000,Coeff.rat (6971029) 5000000,Coeff.rat (152051) 400000],![Coeff.rat (13453073) 5000000,Coeff.rat (15682391) 10000000,Coeff.rat (33086891) 10000000,Coeff.rat (1468799) 5000000,Coeff.rat (1582567) 5000000],![Coeff.rat (68780423) 10000000,Coeff.rat (80417817) 10000000,Coeff.rat (1092807) 10000000,Coeff.rat (1005929) 5000000,Coeff.rat (1482091) 10000000],![Coeff.rat (337191) 78125,Coeff.rat (26353371) 5000000,Coeff.rat (1019249) 10000000,Coeff.rat (735677) 2500000,Coeff.rat (22159) 80000]]
  left := bySign
    ![![Coeff.rat (15569401) 10000000,Coeff.rat (12785731) 10000000,Coeff.rat (1745153) 625000,Coeff.rat (1044569) 5000000,Coeff.rat (395121) 2000000],![Coeff.rat (6662121) 2500000,Coeff.rat (26945647) 10000000,Coeff.rat (25428333) 10000000,Coeff.rat (44319723) 10000000,Coeff.rat (145899) 1000000],![Coeff.rat (12427059) 5000000,Coeff.rat (44913611) 10000000,Coeff.rat (5486147) 5000000,Coeff.rat (5052353) 10000000,Coeff.rat (556657) 2000000],![Coeff.rat (11990407) 10000000,Coeff.rat (516537) 5000000,Coeff.rat (14979761) 5000000,Coeff.rat (270213) 500000,Coeff.rat (35031) 125000]]
    ![![Coeff.rat (844391) 625000,Coeff.rat (11546013) 10000000,Coeff.rat (10737983) 10000000,Coeff.rat (1212183) 10000000,Coeff.rat (3900341) 2000000],![Coeff.rat (1796021) 625000,Coeff.rat (7514661) 2500000,Coeff.rat (7227043) 5000000,Coeff.rat (227351) 2500000,Coeff.rat (19604301) 10000000],![Coeff.rat (4715997) 2500000,Coeff.rat (18086903) 10000000,Coeff.rat (1512623) 2000000,Coeff.rat (740829) 10000000,Coeff.rat (13599153) 10000000],![Coeff.rat (30807009) 5000000,Coeff.rat (18415169) 5000000,Coeff.rat (566487) 10000000,Coeff.rat (538867) 10000000,Coeff.rat (207327) 250000]]
  B := bySign
    ![![0,Coeff.rat (679) 500000,Coeff.rat (1) 40000,Coeff.rat (11293) 2000000,Coeff.rat (10153) 10000000],![0,Coeff.rat (101) 2000000,Coeff.rat (63) 2000000,Coeff.rat (253) 10000000,Coeff.rat (10273) 10000000],![0,Coeff.rat (239) 10000000,Coeff.rat (5067) 2500000,Coeff.rat (28901) 2500000,Coeff.rat (2557) 2500000],![0,Coeff.rat (377) 250000,Coeff.rat (1871) 2500000,Coeff.rat (103223) 10000000,Coeff.rat (2559) 2500000]]
    ![![0,Coeff.rat (19) 625000,Coeff.rat (97) 5000000,Coeff.rat (283) 10000000,Coeff.rat (10409) 10000000],![0,Coeff.rat (3559) 10000000,Coeff.rat (37) 1250000,Coeff.rat (389) 10000000,Coeff.rat (10097) 10000000],![0,Coeff.rat (11) 200000,Coeff.rat (2431) 5000000,Coeff.rat (42519) 10000000,Coeff.rat (10157) 10000000],![0,Coeff.rat (6553) 1250000,Coeff.rat (507) 625000,Coeff.rat (69643) 10000000,Coeff.rat (5071) 5000000]]
  E := bySign
    ![![Coeff.rat (12429) 10000000,Coeff.rat (372) 78125,Coeff.rat (6931) 625000,Coeff.rat (213001) 10000000,Coeff.rat (717) 125000],![Coeff.rat (22219) 10000000,Coeff.rat (2973) 2500000,Coeff.rat (22317) 5000000,Coeff.rat (4641) 2500000,Coeff.rat (1061453) 10000000],![Coeff.rat (10857) 500000,Coeff.rat (273903) 5000000,Coeff.rat (290861) 1000000,Coeff.rat (324849) 5000000,Coeff.rat (506573) 10000000],![Coeff.rat (210893) 10000000,Coeff.rat (113759) 5000000,Coeff.rat (1389) 31250,Coeff.rat (601221) 10000000,Coeff.rat (142213) 2000000]]
    ![![Coeff.rat (5093) 10000000,Coeff.rat (41) 10000000,Coeff.rat (11) 2500000,Coeff.rat (89) 10000000,Coeff.rat (1699) 400000],![Coeff.rat (821) 2000000,Coeff.rat (9139) 5000000,Coeff.rat (4290283) 10000000,Coeff.rat (807) 62500,Coeff.rat (109311) 2000000],![Coeff.rat (198519) 10000000,Coeff.rat (544301) 10000000,Coeff.rat (110799) 2000000,Coeff.rat (4734891) 10000000,Coeff.rat (1065707) 5000000],![Coeff.rat (85963) 5000000,Coeff.rat (3119) 2000000,Coeff.rat (6197999) 10000000,Coeff.rat (610297) 1250000,Coeff.rat (1014713) 10000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (16165941) 10000000,Coeff.rat (31321) 2000000],![Coeff.rat (20307) 2500000,Coeff.rat (12407) 2500000],![Coeff.rat (897) 5000000,Coeff.rat (33) 250000],![Coeff.rat (59742681) 10000000,Coeff.rat (73091) 10000000]]
    ![![Coeff.rat (6006113) 5000000,Coeff.rat (16011) 10000000],![Coeff.rat (407941) 5000000,Coeff.rat (401271) 10000000],![Coeff.rat (1485573) 400000,Coeff.rat (1197) 625000],![Coeff.rat (40087) 2500000,Coeff.rat (1163) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (4395153) 10000000,Coeff.rat (10683) 625000],![Coeff.rat (1483059) 625000,Coeff.rat (26951) 5000000],![Coeff.rat (361) 10000000,Coeff.rat (301) 5000000],![Coeff.rat (847) 10000000,Coeff.rat (20009) 10000000]]
    ![![Coeff.rat (15201) 10000000,Coeff.rat (13) 250000],![Coeff.rat (82231) 1000000,Coeff.rat (370531) 10000000],![Coeff.rat (3863) 312500,Coeff.rat (31433) 10000000],![Coeff.rat (137) 5000000,Coeff.rat (19) 250000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (21335787) 2500000
  delta := Coeff.rat (1231247) 10000000
  scale := Coeff.rat (2669083) 2500000

def model25_1 := packModel frame25_1 schur25_1 curve25_1 bounds25

theorem squares25_1 : model25_1.Squares :=
  pack_squares good25_1 frame25_1_axes

def frame25_2 : Frame := starFrame

theorem frame25_2_axes : frame25_2.axes=axes25_2 := starFrame_axes

def curve25_2 : Curve where
  right := bySign
    ![![starFlat,Coeff.rat (8324131) 5000000,Coeff.rat (2958219) 2000000,Coeff.rat (17674157) 10000000,Coeff.rat (16333289) 5000000],![Coeff.rat (107) 50,Coeff.rat (54072813) 10000000,Coeff.rat (53713251) 10000000,Coeff.rat (117071631) 10000000,Coeff.rat (297191) 62500],![Coeff.rat (7) 1,Coeff.rat (50041) 1000000,Coeff.rat (2264853) 5000000,Coeff.rat (3385097) 2500000,Coeff.rat (1239451) 10000000],![starSteep,Coeff.rat (19536797) 5000000,Coeff.rat (39054607) 10000000,Coeff.rat (59130603) 10000000,Coeff.rat (3925097) 2500000]]
    ![![starFlat,Coeff.rat (10043463) 5000000,Coeff.rat (19312971) 10000000,Coeff.rat (948907) 500000,Coeff.rat (1826041) 10000000],![Coeff.rat (6) 5,Coeff.rat (7495891) 10000000,Coeff.rat (2644547) 2000000,Coeff.rat (5001) 20000,Coeff.rat (14913) 78125],![Coeff.rat (7) 1,Coeff.rat (119999877) 10000000,Coeff.rat (119999413) 10000000,Coeff.rat (1207127) 10000000,Coeff.rat (3416671) 10000000],![starSteep,Coeff.rat (33739509) 10000000,Coeff.rat (2700867) 625000,Coeff.rat (50156561) 10000000,Coeff.rat (602569) 1250000]]
  left := bySign
    ![![starFlat,Coeff.rat (1997489) 1000000,Coeff.rat (3663099) 2000000,Coeff.rat (331377) 250000,Coeff.rat (4995321) 5000000],![starSteep,Coeff.rat (6750267) 2000000,Coeff.rat (18272687) 5000000,Coeff.rat (10953957) 2000000,Coeff.rat (3509147) 1250000],![Coeff.rat (7) 1,Coeff.rat (59978019) 5000000,Coeff.rat (119936077) 10000000,Coeff.rat (1171811) 10000000,Coeff.rat (934433) 2500000],![Coeff.rat (6) 5,Coeff.rat (1723377) 2000000,Coeff.rat (1343817) 5000000,Coeff.rat (60270251) 10000000,Coeff.rat (971741) 5000000]]
    ![![starFlat,Coeff.rat (3276089) 2000000,Coeff.rat (7315703) 5000000,Coeff.rat (8336151) 10000000,Coeff.rat (8872693) 5000000],![starSteep,Coeff.rat (38872009) 10000000,Coeff.rat (6365979) 2000000,Coeff.rat (45524617) 10000000,Coeff.rat (3136239) 2000000],![Coeff.rat (7) 1,Coeff.rat (263319) 5000000,Coeff.rat (7490441) 10000000,Coeff.rat (11341137) 10000000,Coeff.rat (426369) 5000000],![Coeff.rat (107) 50,Coeff.rat (59630863) 10000000,Coeff.rat (6739199) 1000000,Coeff.rat (119988683) 10000000,Coeff.rat (15937009) 10000000]]
  B := bySign
    ![![0,Coeff.rat (285167) 1250000,Coeff.rat (13) 10000000,Coeff.rat (87) 10000000,Coeff.rat (79233) 10000000],![0,Coeff.rat (266893) 400000,Coeff.rat (661) 5000000,Coeff.rat (37) 2000000,Coeff.rat (10343) 10000000],![0,Coeff.rat (143) 5000000,Coeff.rat (367) 10000000,Coeff.rat (6879) 2500000,Coeff.rat (30413) 2000000],![0,Coeff.rat (3215393) 10000000,Coeff.rat (45167) 10000000,Coeff.rat (69) 10000000,Coeff.rat (2017) 2000000]]
    ![![0,Coeff.rat (408373) 2000000,Coeff.rat (61) 10000000,Coeff.rat (79) 5000000,Coeff.rat (5067) 5000000],![0,Coeff.rat (7715253) 10000000,Coeff.rat (52289) 10000000,Coeff.rat (7847) 1250000,Coeff.rat (9691) 5000000],![0,Coeff.rat (101) 2000000,Coeff.rat (1207) 2500000,Coeff.rat (30871) 10000000,Coeff.rat (133061) 10000000],![0,Coeff.rat (2921003) 10000000,Coeff.rat (127) 2500000,Coeff.rat (233) 10000000,Coeff.rat (259) 250000]]
  E := bySign
    ![![Coeff.rat (27697) 2000000,Coeff.rat (212737) 10000000,Coeff.rat (19) 10000000,Coeff.rat (4031) 2500000,Coeff.rat (192883) 10000000],![Coeff.rat (1177) 156250,Coeff.rat (93793) 500000,Coeff.rat (147) 10000000,Coeff.rat (26909) 5000000,Coeff.rat (465557) 5000000],![Coeff.rat (2278227) 10000000,Coeff.rat (3493241) 10000000,Coeff.rat (6373) 5000000,Coeff.rat (38727) 500000,Coeff.rat (1332571) 10000000],![Coeff.rat (71) 10000000,Coeff.rat (21099) 5000000,Coeff.rat (2382307) 10000000,Coeff.rat (31) 5000000,Coeff.rat (76257) 10000000]]
    ![![Coeff.rat (35123) 1250000,Coeff.rat (5221) 1000000,Coeff.rat (219) 10000000,Coeff.rat (137) 10000000,Coeff.rat (940889) 10000000],![Coeff.rat (3) 10000000,Coeff.rat (144087) 2000000,Coeff.rat (4363137) 10000000,Coeff.rat (84169) 10000000,Coeff.rat (31533) 2500000],![Coeff.rat (198657) 1000000,Coeff.rat (4207061) 10000000,Coeff.rat (45677) 10000000,Coeff.rat (92399) 5000000,Coeff.rat (775677) 5000000],![Coeff.rat (115613) 10000000,Coeff.rat (7933) 400000,Coeff.rat (22183) 5000000,Coeff.rat (3026343) 1250000,Coeff.rat (99151) 2500000]]
  taper := ![true,true,false,true]
  eta0 := bySign
    ![![Coeff.rat (3207631) 1000000,Coeff.rat (75217) 10000000],![Coeff.rat (51411587) 10000000,Coeff.rat (111) 5000000],![Coeff.rat (1604659) 2000000,Coeff.rat (2031) 1250000],![Coeff.rat (25454491) 5000000,Coeff.rat (199) 5000000]]
    ![![Coeff.rat (1224133) 400000,Coeff.rat (79) 1250000],![Coeff.rat (26475153) 5000000,Coeff.rat (71) 1250000],![Coeff.rat (714153) 1000000,Coeff.rat (7411) 10000000],![Coeff.rat (49022341) 10000000,Coeff.rat (383) 125000]]
  eta1 := bySign
    ![![Coeff.rat (1) 10000000,Coeff.rat (7) 10000000],![Coeff.rat (1) 2000000,Coeff.rat (1) 400000],![Coeff.rat (57003) 5000000,Coeff.rat (2191) 2000000],![Coeff.rat (3) 10000000,Coeff.rat (31) 10000000]]
    ![![Coeff.rat (1) 10000000,Coeff.rat (1) 1000000],![Coeff.rat (1) 5000000,Coeff.rat (7) 2500000],![Coeff.rat (3881) 5000000,Coeff.rat (17239) 10000000],![Coeff.rat (1) 2500000,Coeff.rat (1) 400000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,Coeff.rat (47) 50,0,0]
  add3 := bySign
    ![0,0,0,Coeff.rat (47) 50]
    ![0,0,0,0]
  beta := Coeff.rat (83021523) 10000000
  delta := Coeff.rat (39628189) 10000000
  scale := Coeff.rat (1) 1

def model25_2 := packModel frame25_2 schur25_2 curve25_2 bounds25

theorem squares25_2 : model25_2.Squares :=
  pack_squares good25_2 frame25_2_axes

def frame25_3 : Frame := ⟨Coeff.rat (9844627) 10000000,Coeff.rat (10155373) 10000000,![Coeff.rat (346534) 9844627,Coeff.rat (-14005679) 9844627,Coeff.rat (-259177) 9844627,Coeff.rat (14128679) 9844627],![Coeff.rat (14082223) 10155373,Coeff.rat (-2594762) 10155373,Coeff.rat (-8219076) 10155373,Coeff.rat (-2402993) 10155373]⟩

theorem frame25_3_axes : frame25_3.axes=axes25_3 := by
  norm_num [frame25_3,Frame.axes,axes25_3]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve25_3 : Curve where
  right := bySign
    ![![Coeff.rat (9299237) 5000000,Coeff.rat (1043221) 625000,Coeff.rat (3080771) 2000000,Coeff.rat (243767) 500000,Coeff.rat (5800013) 2500000],![Coeff.rat (2146799) 1000000,Coeff.rat (20923273) 5000000,Coeff.rat (15524297) 2000000,Coeff.rat (12129) 125000,Coeff.rat (25399249) 10000000],![Coeff.rat (34059267) 10000000,Coeff.rat (250141) 5000000,Coeff.rat (748113) 400000,Coeff.rat (56589) 1000000,Coeff.rat (3505699) 5000000],![Coeff.rat (34903761) 10000000,Coeff.rat (18252761) 5000000,Coeff.rat (32664417) 10000000,Coeff.rat (68102251) 10000000,Coeff.rat (628101) 312500]]
    ![![Coeff.rat (4653923) 2500000,Coeff.rat (19514783) 10000000,Coeff.rat (1223047) 625000,Coeff.rat (72819) 40000,Coeff.rat (3597763) 10000000],![Coeff.rat (11583599) 10000000,Coeff.rat (773229) 2500000,Coeff.rat (1203163) 5000000,Coeff.rat (14333043) 2500000,Coeff.rat (922399) 5000000],![Coeff.rat (83253053) 10000000,Coeff.rat (97920939) 10000000,Coeff.rat (755737) 5000000,Coeff.rat (4090537) 10000000,Coeff.rat (558563) 2000000],![Coeff.rat (34672343) 10000000,Coeff.rat (33928303) 10000000,Coeff.rat (46181191) 10000000,Coeff.rat (12171189) 5000000,Coeff.rat (250403) 5000000]]
  left := bySign
    ![![Coeff.rat (1237317) 625000,Coeff.rat (20813069) 10000000,Coeff.rat (9543677) 5000000,Coeff.rat (4587871) 2500000,Coeff.rat (413427) 1250000],![Coeff.rat (34090439) 10000000,Coeff.rat (16662677) 5000000,Coeff.rat (9298987) 2500000,Coeff.rat (17597013) 5000000,Coeff.rat (111201) 625000],![Coeff.rat (19682659) 2500000,Coeff.rat (111251501) 10000000,Coeff.rat (2152951) 10000000,Coeff.rat (3889227) 10000000,Coeff.rat (4150959) 10000000],![Coeff.rat (454229) 625000,Coeff.rat (7486041) 10000000,Coeff.rat (5919321) 10000000,Coeff.rat (9718137) 5000000,Coeff.rat (1252703) 5000000]]
    ![![Coeff.rat (3933163) 2000000,Coeff.rat (18033273) 10000000,Coeff.rat (4244007) 2500000,Coeff.rat (3318497) 10000000,Coeff.rat (10601629) 5000000],![Coeff.rat (17104827) 5000000,Coeff.rat (35441507) 10000000,Coeff.rat (24306559) 5000000,Coeff.rat (250897) 2500000,Coeff.rat (8204761) 1250000],![Coeff.rat (7350501) 2500000,Coeff.rat (3064811) 10000000,Coeff.rat (27871099) 10000000,Coeff.rat (4757) 80000,Coeff.rat (721917) 1250000],![Coeff.rat (17679611) 10000000,Coeff.rat (21672201) 5000000,Coeff.rat (29999773) 2500000,Coeff.rat (626003) 312500,Coeff.rat (19441967) 5000000]]
  B := bySign
    ![![0,Coeff.rat (1207837) 5000000,Coeff.rat (4861) 10000000,Coeff.rat (69) 5000000,Coeff.rat (637) 625000],![0,Coeff.rat (5694317) 10000000,Coeff.rat (179) 5000000,Coeff.rat (77) 2000000,Coeff.rat (10593) 10000000],![0,Coeff.rat (321301) 500000,Coeff.rat (2353) 1250000,Coeff.rat (67837) 10000000,Coeff.rat (2523) 2500000],![0,Coeff.rat (3638731) 10000000,Coeff.rat (387) 10000000,Coeff.rat (237) 5000000,Coeff.rat (10121) 10000000]]
    ![![0,Coeff.rat (132659) 625000,Coeff.rat (179) 5000000,Coeff.rat (3) 100000,Coeff.rat (10289) 10000000],![0,Coeff.rat (6185183) 10000000,Coeff.rat (197) 10000000,Coeff.rat (151) 5000000,Coeff.rat (10381) 10000000],![0,Coeff.rat (197481) 200000,Coeff.rat (12207) 5000000,Coeff.rat (51371) 5000000,Coeff.rat (10129) 10000000],![0,Coeff.rat (2913151) 10000000,Coeff.rat (139) 10000000,Coeff.rat (297) 10000000,Coeff.rat (1051) 1000000]]
  E := bySign
    ![![Coeff.rat (1) 4000,Coeff.rat (1) 10000000,Coeff.rat (3861) 1250000,Coeff.rat (57531) 2500000,Coeff.rat (102553) 5000000],![Coeff.rat (2501) 10000000,Coeff.rat (79251) 10000000,Coeff.rat (4271) 1250000,Coeff.rat (283417) 10000000,Coeff.rat (260173) 2500000],![Coeff.rat (2519) 10000000,Coeff.rat (1) 400000,Coeff.rat (678843) 10000000,Coeff.rat (2527961) 10000000,Coeff.rat (310009) 5000000],![Coeff.rat (2501) 10000000,Coeff.rat (91437) 10000000,Coeff.rat (112721) 2500000,Coeff.rat (142763) 1250000,Coeff.rat (84207) 1250000]]
    ![![Coeff.rat (1) 4000,Coeff.rat (7123) 5000000,Coeff.rat (1379) 400000,Coeff.rat (20041) 10000000,Coeff.rat (100721) 5000000],![Coeff.rat (2501) 10000000,Coeff.rat (7873) 2000000,Coeff.rat (70127) 2500000,Coeff.rat (351) 5000000,Coeff.rat (91671) 2500000],![Coeff.rat (2539) 10000000,Coeff.rat (1529) 156250,Coeff.rat (396457) 10000000,Coeff.rat (888977) 2500000,Coeff.rat (178537) 2000000],![Coeff.rat (1) 4000,Coeff.rat (1) 10000000,Coeff.rat (1) 2500000,Coeff.rat (173413) 2500000,Coeff.rat (3191987) 2500000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (8183893) 2500000,Coeff.rat (5392913) 10000000],![Coeff.rat (2604437) 500000,Coeff.rat (38331737) 10000000],![Coeff.rat (89998913) 10000000,Coeff.rat (9669) 1250000],![Coeff.rat (2009479) 312500,Coeff.rat (9505047) 10000000]]
    ![![Coeff.rat (3930217) 1250000,Coeff.rat (3808821) 10000000],![Coeff.rat (31448989) 5000000,Coeff.rat (54907349) 10000000],![Coeff.rat (70851469) 10000000,Coeff.rat (24141) 1250000],![Coeff.rat (5538121) 1000000,Coeff.rat (2729) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (7) 10000000,Coeff.rat (81) 10000000],![Coeff.rat (23) 5000000,Coeff.rat (3983) 2500000],![Coeff.rat (289) 5000000,Coeff.rat (53889) 10000000],![Coeff.rat (403) 10000000,Coeff.rat (723) 10000000]]
    ![![Coeff.rat (2081) 10000000,Coeff.rat (843) 10000000],![Coeff.rat (3) 625000,Coeff.rat (17437) 2000000],![Coeff.rat (93153) 5000000,Coeff.rat (214717) 10000000],![Coeff.rat (11) 10000000,Coeff.rat (21) 1250000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (20743277) 2500000
  delta := Coeff.rat (18432159) 5000000
  scale := Coeff.rat (2500947) 2500000

def model25_3 := packModel frame25_3 schur25_3 curve25_3 bounds25

theorem squares25_3 : model25_3.Squares :=
  pack_squares good25_3 frame25_3_axes

def models25 : Fin 4 → Model := ![model25_0,model25_1,model25_2,model25_3]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.squares25_0
#print axioms KuramotoCore.Round12.SmallArc.squares25_1
#print axioms KuramotoCore.Round12.SmallArc.squares25_2
#print axioms KuramotoCore.Round12.SmallArc.squares25_3
