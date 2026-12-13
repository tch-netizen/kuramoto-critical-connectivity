import SmallModelPack
import SmallSchur21

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open SmallSign

def bounds21 : Bounds where
  x0 := ![Coeff.rat (122270071792969) 125000000000000,Coeff.rat (268020445675001) 500000000000000,Coeff.rat (-453613116374999) 500000000000000,Coeff.rat (-182450695718749) 500000000000000]
  x1 := ![Coeff.rat (251354014937501) 500000000000000,Coeff.rat (124363503354167) 125000000000000,Coeff.rat (-202259101437499) 500000000000000,Coeff.rat (-433127703187499) 500000000000000]
  y1 := ![Coeff.rat (125000000606093) 250000000000000,Coeff.rat (84091618938069) 1000000000000000,Coeff.rat (-499999995151259) 1000000000000000,Coeff.rat (1) 500000000000000]
  y3 := ![Coeff.rat (500000002686763) 1000000000000000,Coeff.rat (1) 500000000000000,Coeff.rat (-124999998656619) 250000000000000,Coeff.rat (84091618938069) 1000000000000000]
  i1 := Coeff.rat (108964003676661) 100000000000000
  i3 := Coeff.rat (1102260895795291) 1000000000000000

def frame21_0 : Frame := ⟨Coeff.rat (1661797) 2000000,Coeff.rat (2338203) 2000000,![Coeff.rat (119014) 8308985,Coeff.rat (-12903734) 8308985,Coeff.rat (96312) 8308985,Coeff.rat (2611045) 1661797],![Coeff.rat (15213326) 11691015,Coeff.rat (-498148) 1670145,Coeff.rat (-13381213) 11691015,Coeff.rat (-206358) 779401]⟩

theorem frame21_0_axes : frame21_0.axes=axes21_0 := by
  norm_num [frame21_0,Frame.axes,axes21_0]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve21_0 : Curve where
  right := bySign
    ![![Coeff.rat (20230403) 10000000,Coeff.rat (8905433) 5000000,Coeff.rat (6098439) 5000000,Coeff.rat (125977) 2500000,Coeff.rat (33668991) 10000000],![Coeff.rat (2221893) 2000000,Coeff.rat (214049) 250000,Coeff.rat (8368041) 10000000,Coeff.rat (62989) 1250000,Coeff.rat (9979417) 2000000],![Coeff.rat (30920263) 5000000,Coeff.rat (11108773) 1000000,Coeff.rat (11787039) 1250000,Coeff.rat (251959) 5000000,Coeff.rat (203913) 500000],![Coeff.rat (6121599) 2000000,Coeff.rat (20348637) 10000000,Coeff.rat (68209159) 10000000,Coeff.rat (504107) 10000000,Coeff.rat (11091711) 10000000]]
    ![![Coeff.rat (10280893) 5000000,Coeff.rat (4566677) 2500000,Coeff.rat (33338789) 10000000,Coeff.rat (1840269) 5000000,Coeff.rat (3367399) 10000000],![Coeff.rat (66671) 80000,Coeff.rat (1679651) 2500000,Coeff.rat (2520739) 2000000,Coeff.rat (4598959) 2000000,Coeff.rat (2995029) 10000000],![Coeff.rat (20816941) 2000000,Coeff.rat (93510793) 10000000,Coeff.rat (429671) 5000000,Coeff.rat (109849) 625000,Coeff.rat (412561) 1250000],![Coeff.rat (30992777) 10000000,Coeff.rat (5205777) 2000000,Coeff.rat (34401909) 10000000,Coeff.rat (251979) 5000000,Coeff.rat (4289967) 10000000]]
  left := bySign
    ![![Coeff.rat (10502423) 5000000,Coeff.rat (2246537) 1000000,Coeff.rat (30882999) 10000000,Coeff.rat (1726981) 10000000,Coeff.rat (504001) 10000000],![Coeff.rat (30466681) 10000000,Coeff.rat (14875789) 5000000,Coeff.rat (19962273) 10000000,Coeff.rat (25238391) 10000000,Coeff.rat (387553) 5000000],![Coeff.rat (59933249) 5000000,Coeff.rat (78557991) 10000000,Coeff.rat (525769) 10000000,Coeff.rat (505791) 10000000,Coeff.rat (2253213) 10000000],![Coeff.rat (1725569) 2000000,Coeff.rat (9050741) 10000000,Coeff.rat (305531) 250000,Coeff.rat (1057687) 500000,Coeff.rat (1757077) 5000000]]
    ![![Coeff.rat (10728807) 5000000,Coeff.rat (11712263) 5000000,Coeff.rat (2102461) 2500000,Coeff.rat (31503) 625000,Coeff.rat (355433) 125000],![Coeff.rat (29811747) 10000000,Coeff.rat (33883281) 10000000,Coeff.rat (23715731) 5000000,Coeff.rat (25197) 500000,Coeff.rat (6784561) 5000000],![Coeff.rat (79542159) 10000000,Coeff.rat (119516369) 10000000,Coeff.rat (76085871) 10000000,Coeff.rat (128617) 2500000,Coeff.rat (362157) 2500000],![Coeff.rat (14240671) 10000000,Coeff.rat (9450017) 10000000,Coeff.rat (227633) 250000,Coeff.rat (7873) 156250,Coeff.rat (2712147) 2000000]]
  B := bySign
    ![![0,Coeff.rat (1789) 10000000,Coeff.rat (891) 5000000,Coeff.rat (1767) 10000000,Coeff.rat (1177) 1000000],![0,Coeff.rat (941) 5000000,Coeff.rat (111) 625000,Coeff.rat (1761) 10000000,Coeff.rat (39657) 10000000],![0,Coeff.rat (441) 2500000,Coeff.rat (351) 2000000,Coeff.rat (1751) 10000000,Coeff.rat (6493) 625000],![0,Coeff.rat (71559) 10000000,Coeff.rat (2727) 5000000,Coeff.rat (439) 1250000,Coeff.rat (5313) 5000000]]
    ![![0,Coeff.rat (439) 2000000,Coeff.rat (447) 2500000,Coeff.rat (177) 1000000,Coeff.rat (11767) 10000000],![0,Coeff.rat (2043) 10000000,Coeff.rat (1023) 5000000,Coeff.rat (1831) 10000000,Coeff.rat (143623) 10000000],![0,Coeff.rat (347) 2500000,Coeff.rat (683) 1000000,Coeff.rat (38163) 10000000,Coeff.rat (4463) 400000],![0,Coeff.rat (891) 5000000,Coeff.rat (71) 400000,Coeff.rat (881) 5000000,Coeff.rat (5881) 5000000]]
  E := bySign
    ![![Coeff.rat (2412) 78125,Coeff.rat (267437) 10000000,Coeff.rat (907) 10000000,Coeff.rat (883) 10000000,Coeff.rat (4299469) 10000000],![Coeff.rat (192917) 10000000,Coeff.rat (44819) 2000000,Coeff.rat (903) 10000000,Coeff.rat (425739) 5000000,Coeff.rat (216109) 2500000],![Coeff.rat (18539) 5000000,Coeff.rat (59611) 10000000,Coeff.rat (25401) 10000000,Coeff.rat (12486327) 5000000,Coeff.rat (2782807) 10000000],![Coeff.rat (110707) 5000000,Coeff.rat (2387) 250000,Coeff.rat (5901) 156250,Coeff.rat (557169) 2500000,Coeff.rat (599801) 10000000]]
    ![![Coeff.rat (102121) 5000000,Coeff.rat (41653) 2000000,Coeff.rat (191673) 5000000,Coeff.rat (893) 10000000,Coeff.rat (617393) 10000000],![Coeff.rat (44911) 2000000,Coeff.rat (126769) 5000000,Coeff.rat (50719) 5000000,Coeff.rat (518631) 10000000,Coeff.rat (80279) 2000000],![Coeff.rat (3179) 10000000,Coeff.rat (48477) 10000000,Coeff.rat (119169) 10000000,Coeff.rat (3846947) 5000000,Coeff.rat (1781223) 10000000],![Coeff.rat (5159) 250000,Coeff.rat (883) 500000,Coeff.rat (1094383) 10000000,Coeff.rat (125217) 5000000,Coeff.rat (229543) 5000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (70728633) 10000000,Coeff.rat (1799897) 200000],![Coeff.rat (4584953) 5000000,Coeff.rat (3963) 10000000],![Coeff.rat (107) 500000,Coeff.rat (947) 2500000],![Coeff.rat (4176081) 5000000,Coeff.rat (4517) 2500000]]
    ![![Coeff.rat (33126541) 5000000,Coeff.rat (5531103) 625000],![Coeff.rat (1977329) 2000000,Coeff.rat (2759) 5000000],![Coeff.rat (123) 500000,Coeff.rat (1303) 5000000],![Coeff.rat (4211) 10000000,Coeff.rat (3903) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (687) 2500000,Coeff.rat (431) 2000000],![Coeff.rat (3869) 10000000,Coeff.rat (829) 2000000],![Coeff.rat (67) 312500,Coeff.rat (3757) 10000000],![Coeff.rat (3509) 10000000,Coeff.rat (2879) 10000000]]
    ![![Coeff.rat (1023) 5000000,Coeff.rat (3999) 10000000],![Coeff.rat (4103) 10000000,Coeff.rat (4371) 10000000],![Coeff.rat (309) 1250000,Coeff.rat (261) 1000000],![Coeff.rat (2983) 10000000,Coeff.rat (3957) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (39078087) 2000000
  delta := Coeff.rat (22438151) 5000000
  scale := Coeff.rat (17913261) 10000000

def model21_0 := packModel frame21_0 schur21_0 curve21_0 bounds21

theorem squares21_0 : model21_0.Squares :=
  pack_squares good21_0 frame21_0_axes

def frame21_1 : Frame := ⟨Coeff.rat (1010909) 1000000,Coeff.rat (989091) 1000000,![Coeff.rat (1279731) 5054545,Coeff.rat (-14194553) 10109090,Coeff.rat (2322057) 10109090,Coeff.rat (13324729) 10109090],![Coeff.rat (6868024) 4945455,Coeff.rat (-919619) 3296970,Coeff.rat (-7142207) 4945455,Coeff.rat (-4333249) 9890910]⟩

theorem frame21_1_axes : frame21_1.axes=axes21_1 := by
  norm_num [frame21_1,Frame.axes,axes21_1]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve21_1 : Curve where
  right := bySign
    ![![Coeff.rat (10820757) 5000000,Coeff.rat (23470231) 10000000,Coeff.rat (3662533) 2000000,Coeff.rat (252451) 5000000,Coeff.rat (2315967) 1000000],![Coeff.rat (13215967) 10000000,Coeff.rat (8351653) 10000000,Coeff.rat (9013433) 10000000,Coeff.rat (6377003) 10000000,Coeff.rat (5627341) 2500000],![Coeff.rat (1377351) 312500,Coeff.rat (6189089) 2000000,Coeff.rat (550667) 10000000,Coeff.rat (127593) 2500000,Coeff.rat (346221) 1250000],![Coeff.rat (29432649) 5000000,Coeff.rat (48814521) 5000000,Coeff.rat (504317) 10000000,Coeff.rat (292849) 5000000,Coeff.rat (7558493) 10000000]]
    ![![Coeff.rat (21436831) 10000000,Coeff.rat (11031053) 5000000,Coeff.rat (11648723) 5000000,Coeff.rat (252047) 5000000,Coeff.rat (3082449) 10000000],![Coeff.rat (2553539) 2000000,Coeff.rat (21075677) 10000000,Coeff.rat (1022793) 500000,Coeff.rat (157103) 2500000,Coeff.rat (1328531) 10000000],![Coeff.rat (1199249) 156250,Coeff.rat (2765861) 10000000,Coeff.rat (119995687) 10000000,Coeff.rat (314773) 5000000,Coeff.rat (43347) 200000],![Coeff.rat (428438) 78125,Coeff.rat (3080841) 625000,Coeff.rat (312183) 5000000,Coeff.rat (283559) 400000,Coeff.rat (2332999) 10000000]]
  left := bySign
    ![![Coeff.rat (731543) 625000,Coeff.rat (3170807) 2500000,Coeff.rat (10939913) 5000000,Coeff.rat (818059) 10000000,Coeff.rat (15651) 125000],![Coeff.rat (12103453) 5000000,Coeff.rat (21807471) 10000000,Coeff.rat (28245743) 10000000,Coeff.rat (504079) 10000000,Coeff.rat (1296477) 5000000],![Coeff.rat (65706587) 10000000,Coeff.rat (33738739) 10000000,Coeff.rat (568663) 10000000,Coeff.rat (453239) 5000000,Coeff.rat (2329517) 10000000],![Coeff.rat (20241083) 10000000,Coeff.rat (572827) 1000000,Coeff.rat (47947087) 5000000,Coeff.rat (13069) 50000,Coeff.rat (2180863) 5000000]]
    ![![Coeff.rat (10911701) 10000000,Coeff.rat (500623) 625000,Coeff.rat (8710569) 10000000,Coeff.rat (50391) 1000000,Coeff.rat (21981377) 10000000],![Coeff.rat (2965449) 1250000,Coeff.rat (5538257) 2500000,Coeff.rat (21257927) 10000000,Coeff.rat (63023) 1250000,Coeff.rat (5679069) 2500000],![Coeff.rat (63471237) 10000000,Coeff.rat (119288741) 10000000,Coeff.rat (34841787) 10000000,Coeff.rat (125881) 2500000,Coeff.rat (152969) 156250],![Coeff.rat (5342211) 2000000,Coeff.rat (519581) 125000,Coeff.rat (261007) 5000000,Coeff.rat (63349) 1250000,Coeff.rat (3412621) 10000000]]
  B := bySign
    ![![0,Coeff.rat (2603) 10000000,Coeff.rat (1507) 5000000,Coeff.rat (3861) 5000000,Coeff.rat (8151) 2000000],![0,Coeff.rat (1863) 2000000,Coeff.rat (893) 5000000,Coeff.rat (353) 2000000,Coeff.rat (11763) 10000000],![0,Coeff.rat (1809) 10000000,Coeff.rat (347) 1250000,Coeff.rat (2747) 2000000,Coeff.rat (44979) 5000000],![0,Coeff.rat (209) 1250000,Coeff.rat (9789) 10000000,Coeff.rat (82823) 10000000,Coeff.rat (5369) 5000000]]
    ![![0,Coeff.rat (451) 2500000,Coeff.rat (357) 2000000,Coeff.rat (883) 5000000,Coeff.rat (2941) 2500000],![0,Coeff.rat (761) 625000,Coeff.rat (243) 1000000,Coeff.rat (1523) 2500000,Coeff.rat (46951) 10000000],![0,Coeff.rat (369) 2500000,Coeff.rat (193) 1250000,Coeff.rat (449) 1000000,Coeff.rat (23419) 2500000],![0,Coeff.rat (5041) 10000000,Coeff.rat (1709) 10000000,Coeff.rat (879) 5000000,Coeff.rat (108531) 10000000]]
  E := bySign
    ![![Coeff.rat (60819) 2000000,Coeff.rat (16239) 2000000,Coeff.rat (162421) 1250000,Coeff.rat (59163) 5000000,Coeff.rat (414481) 10000000],![Coeff.rat (79751) 2500000,Coeff.rat (299083) 10000000,Coeff.rat (333237) 10000000,Coeff.rat (99) 80000,Coeff.rat (1405317) 10000000],![Coeff.rat (11871) 10000000,Coeff.rat (9476401) 10000000,Coeff.rat (528649) 1250000,Coeff.rat (16446349) 10000000,Coeff.rat (2167039) 10000000],![Coeff.rat (102097) 2500000,Coeff.rat (91369) 2000000,Coeff.rat (44103) 1000000,Coeff.rat (653481) 5000000,Coeff.rat (333127) 2000000]]
    ![![Coeff.rat (385217) 10000000,Coeff.rat (26019) 2000000,Coeff.rat (599957) 10000000,Coeff.rat (889) 10000000,Coeff.rat (156607) 2500000],![Coeff.rat (181357) 5000000,Coeff.rat (15497) 10000000,Coeff.rat (239539) 2500000,Coeff.rat (477) 2000000,Coeff.rat (628567) 10000000],![Coeff.rat (3039) 10000000,Coeff.rat (47869) 1250000,Coeff.rat (279199) 5000000,Coeff.rat (13149) 500000,Coeff.rat (4282063) 10000000],![Coeff.rat (182299) 5000000,Coeff.rat (1941351) 10000000,Coeff.rat (230587) 5000000,Coeff.rat (671171) 2000000,Coeff.rat (644211) 10000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (3991) 5000000,Coeff.rat (4103) 10000000],![Coeff.rat (3880023) 1250000,Coeff.rat (7461) 4000],![Coeff.rat (503) 1250000,Coeff.rat (481) 1250000],![Coeff.rat (137759) 625000,Coeff.rat (42441) 5000000]]
    ![![Coeff.rat (20424003) 5000000,Coeff.rat (50298837) 10000000],![Coeff.rat (283) 500000,Coeff.rat (2003) 5000000],![Coeff.rat (82787) 10000000,Coeff.rat (399) 200000],![Coeff.rat (2509) 10000000,Coeff.rat (67) 200000]]
  eta1 := bySign
    ![![Coeff.rat (10601) 10000000,Coeff.rat (4559) 10000000],![Coeff.rat (1889) 10000000,Coeff.rat (290603) 312500],![Coeff.rat (201) 500000,Coeff.rat (119) 312500],![Coeff.rat (833) 2500000,Coeff.rat (5337) 1000000]]
    ![![Coeff.rat (2789) 10000000,Coeff.rat (393) 1000000],![Coeff.rat (2629) 5000000,Coeff.rat (3969) 10000000],![Coeff.rat (106747) 10000000,Coeff.rat (34601) 10000000],![Coeff.rat (1261) 5000000,Coeff.rat (1679) 5000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (149980201) 5000000
  delta := Coeff.rat (288463) 10000000
  scale := Coeff.rat (54359) 31250

def model21_1 := packModel frame21_1 schur21_1 curve21_1 bounds21

theorem squares21_1 : model21_1.Squares :=
  pack_squares good21_1 frame21_1_axes

def frame21_2 : Frame := ⟨Coeff.rat (9965643) 10000000,Coeff.rat (10034357) 10000000,![Coeff.rat (2137723) 9965643,Coeff.rat (-13998544) 9965643,Coeff.rat (1543570) 9965643,Coeff.rat (14256331) 9965643],![Coeff.rat (13888964) 10034357,Coeff.rat (-2636030) 10034357,Coeff.rat (-13185698) 10034357,Coeff.rat (-3266038) 10034357]⟩

theorem frame21_2_axes : frame21_2.axes=axes21_2 := by
  norm_num [frame21_2,Frame.axes,axes21_2]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve21_2 : Curve where
  right := bySign
    ![![Coeff.rat (1015361) 500000,Coeff.rat (2435137) 1250000,Coeff.rat (3289899) 2000000,Coeff.rat (503907) 10000000,Coeff.rat (22031053) 10000000],![Coeff.rat (11702929) 10000000,Coeff.rat (4917871) 5000000,Coeff.rat (109473) 2000000,Coeff.rat (1263913) 1250000,Coeff.rat (9108579) 2000000],![Coeff.rat (69023651) 10000000,Coeff.rat (9236707) 10000000,Coeff.rat (128713) 1000000,Coeff.rat (984183) 5000000,Coeff.rat (772687) 5000000],![Coeff.rat (24895281) 5000000,Coeff.rat (61501223) 10000000,Coeff.rat (57693669) 10000000,Coeff.rat (519293) 10000000,Coeff.rat (12541317) 10000000]]
    ![![Coeff.rat (4159949) 2000000,Coeff.rat (9790939) 5000000,Coeff.rat (13657429) 5000000,Coeff.rat (252041) 5000000,Coeff.rat (3529) 12500],![Coeff.rat (1096721) 1000000,Coeff.rat (12298691) 5000000,Coeff.rat (250589) 200000,Coeff.rat (7051) 100000,Coeff.rat (592423) 5000000],![Coeff.rat (85384749) 10000000,Coeff.rat (4132343) 2000000,Coeff.rat (9157787) 1250000,Coeff.rat (33961567) 5000000,Coeff.rat (201803) 625000],![Coeff.rat (45274277) 10000000,Coeff.rat (24300211) 5000000,Coeff.rat (62991) 1250000,Coeff.rat (3021379) 5000000,Coeff.rat (689247) 5000000]]
  left := bySign
    ![![Coeff.rat (12957) 8000,Coeff.rat (4080151) 2500000,Coeff.rat (13032123) 5000000,Coeff.rat (1951243) 2500000,Coeff.rat (1301159) 10000000],![Coeff.rat (26457471) 10000000,Coeff.rat (12229263) 5000000,Coeff.rat (3403607) 1250000,Coeff.rat (62999) 1250000,Coeff.rat (2937569) 10000000],![Coeff.rat (9248781) 1250000,Coeff.rat (144939) 100000,Coeff.rat (11808) 78125,Coeff.rat (51289) 200000,Coeff.rat (3104011) 5000000],![Coeff.rat (1548497) 1250000,Coeff.rat (3943039) 2500000,Coeff.rat (38500833) 10000000,Coeff.rat (5341937) 10000000,Coeff.rat (4008679) 10000000]]
    ![![Coeff.rat (7355483) 5000000,Coeff.rat (12701643) 10000000,Coeff.rat (10292473) 10000000,Coeff.rat (125971) 2500000,Coeff.rat (26186757) 10000000],![Coeff.rat (6605969) 2500000,Coeff.rat (29272641) 10000000,Coeff.rat (441673) 200000,Coeff.rat (25203) 500000,Coeff.rat (5433341) 2500000],![Coeff.rat (72003163) 10000000,Coeff.rat (119818603) 10000000,Coeff.rat (23989423) 2000000,Coeff.rat (119992767) 10000000,Coeff.rat (72197) 1250000],![Coeff.rat (15116087) 10000000,Coeff.rat (1118351) 312500,Coeff.rat (252113) 5000000,Coeff.rat (251961) 5000000,Coeff.rat (11859271) 10000000]]
  B := bySign
    ![![0,Coeff.rat (887) 5000000,Coeff.rat (89) 500000,Coeff.rat (1771) 10000000,Coeff.rat (10523) 2000000],![0,Coeff.rat (379) 2000000,Coeff.rat (921) 5000000,Coeff.rat (891) 5000000,Coeff.rat (5883) 5000000],![0,Coeff.rat (8061) 10000000,Coeff.rat (4259) 1250000,Coeff.rat (17793) 2500000,Coeff.rat (84501) 10000000],![0,Coeff.rat (2023) 10000000,Coeff.rat (137) 625000,Coeff.rat (2519) 1250000,Coeff.rat (10709) 10000000]]
    ![![0,Coeff.rat (179) 1000000,Coeff.rat (179) 1000000,Coeff.rat (1789) 10000000,Coeff.rat (11787) 10000000],![0,Coeff.rat (63161) 10000000,Coeff.rat (927) 5000000,Coeff.rat (7737) 10000000,Coeff.rat (37619) 10000000],![0,Coeff.rat (351) 2500000,Coeff.rat (379) 2500000,Coeff.rat (1653) 10000000,Coeff.rat (39229) 2500000],![0,Coeff.rat (7) 40000,Coeff.rat (1753) 10000000,Coeff.rat (7) 40000,Coeff.rat (11759) 10000000]]
  E := bySign
    ![![Coeff.rat (250553) 10000000,Coeff.rat (158459) 5000000,Coeff.rat (227) 2500000,Coeff.rat (120133) 1250000,Coeff.rat (19719) 500000],![Coeff.rat (102069) 2500000,Coeff.rat (1421) 10000000,Coeff.rat (322611) 5000000,Coeff.rat (3453) 10000000,Coeff.rat (256569) 5000000],![Coeff.rat (15241) 10000000,Coeff.rat (11912221) 10000000,Coeff.rat (15548579) 10000000,Coeff.rat (134689) 10000000,Coeff.rat (57283) 1250000],![Coeff.rat (645319) 10000000,Coeff.rat (65119) 10000000,Coeff.rat (827823) 10000000,Coeff.rat (3573197) 10000000,Coeff.rat (326137) 2500000]]
    ![![Coeff.rat (177799) 5000000,Coeff.rat (17179) 2500000,Coeff.rat (162179) 2500000,Coeff.rat (23447) 10000000,Coeff.rat (569251) 10000000],![Coeff.rat (83389) 2500000,Coeff.rat (91903) 10000000,Coeff.rat (1688079) 10000000,Coeff.rat (21051) 10000000,Coeff.rat (60269) 1250000],![Coeff.rat (9327) 10000000,Coeff.rat (125391) 5000000,Coeff.rat (23257) 1000000,Coeff.rat (85663) 10000000,Coeff.rat (1941519) 10000000],![Coeff.rat (101017) 2000000,Coeff.rat (23651) 10000000,Coeff.rat (819043) 1000000,Coeff.rat (123) 1250000,Coeff.rat (395703) 2000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (99) 250000,Coeff.rat (981) 2500000],![Coeff.rat (588293) 10000000,Coeff.rat (69271763) 10000000],![Coeff.rat (783) 2000000,Coeff.rat (373) 1000000],![Coeff.rat (23038467) 10000000,Coeff.rat (260717) 2000000]]
    ![![Coeff.rat (123) 312500,Coeff.rat (3222983) 400000],![Coeff.rat (419) 500000,Coeff.rat (309) 625000],![Coeff.rat (583) 2500000,Coeff.rat (193) 625000],![Coeff.rat (4023) 10000000,Coeff.rat (3921) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (4059) 10000000,Coeff.rat (993) 2500000],![Coeff.rat (613137) 2000000,Coeff.rat (300943) 400000],![Coeff.rat (3867) 10000000,Coeff.rat (743) 2000000],![Coeff.rat (3733) 10000000,Coeff.rat (6643) 5000000]]
    ![![Coeff.rat (2029) 5000000,Coeff.rat (3917) 10000000],![Coeff.rat (5247) 10000000,Coeff.rat (847) 2000000],![Coeff.rat (73) 312500,Coeff.rat (773) 2500000],![Coeff.rat (4099) 10000000,Coeff.rat (3937) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (294723167) 10000000
  delta := Coeff.rat (18993) 10000000
  scale := Coeff.rat (17570117) 10000000

def model21_2 := packModel frame21_2 schur21_2 curve21_2 bounds21

theorem squares21_2 : model21_2.Squares :=
  pack_squares good21_2 frame21_2_axes

def frame21_3 : Frame := ⟨Coeff.rat (4386093) 5000000,Coeff.rat (5613907) 5000000,![Coeff.rat (338639) 8772186,Coeff.rat (-6855506) 4386093,Coeff.rat (67001) 8772186,Coeff.rat (6982906) 4386093],![Coeff.rat (14198655) 11227814,Coeff.rat (-1004465) 11227814,Coeff.rat (-343061) 193583,Coeff.rat (-766715) 11227814]⟩

theorem frame21_3_axes : frame21_3.axes=axes21_3 := by
  norm_num [frame21_3,Frame.axes,axes21_3]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve21_3 : Curve where
  right := bySign
    ![![Coeff.rat (305499) 100000,Coeff.rat (27091531) 10000000,Coeff.rat (253041) 5000000,Coeff.rat (969173) 500000,Coeff.rat (6245541) 1250000],![Coeff.rat (9893107) 2500000,Coeff.rat (43378177) 10000000,Coeff.rat (503929) 10000000,Coeff.rat (119996157) 10000000,Coeff.rat (4033597) 1250000],![Coeff.rat (2357439) 625000,Coeff.rat (2436423) 10000000,Coeff.rat (11788371) 1000000,Coeff.rat (255023) 5000000,Coeff.rat (3650889) 2000000],![Coeff.rat (10196417) 5000000,Coeff.rat (20208749) 10000000,Coeff.rat (28458069) 10000000,Coeff.rat (51637157) 10000000,Coeff.rat (6658697) 2000000]]
    ![![Coeff.rat (37236007) 10000000,Coeff.rat (6168311) 2000000,Coeff.rat (32594979) 10000000,Coeff.rat (126023) 2500000,Coeff.rat (5472413) 10000000],![Coeff.rat (8921111) 2500000,Coeff.rat (26412359) 10000000,Coeff.rat (10799827) 5000000,Coeff.rat (2613241) 1000000,Coeff.rat (4133) 12500],![Coeff.rat (7810641) 2500000,Coeff.rat (27624251) 10000000,Coeff.rat (119980527) 10000000,Coeff.rat (33458583) 10000000,Coeff.rat (4464591) 10000000],![Coeff.rat (11022471) 5000000,Coeff.rat (5400147) 2500000,Coeff.rat (47975057) 10000000,Coeff.rat (20763) 312500,Coeff.rat (1664629) 10000000]]
  left := bySign
    ![![Coeff.rat (8987461) 2500000,Coeff.rat (15007661) 5000000,Coeff.rat (6758281) 2500000,Coeff.rat (67647) 500000,Coeff.rat (1875159) 10000000],![Coeff.rat (596471) 312500,Coeff.rat (21583457) 10000000,Coeff.rat (14356119) 5000000,Coeff.rat (21587) 312500,Coeff.rat (376983) 2500000],![Coeff.rat (8943821) 2500000,Coeff.rat (8123439) 2500000,Coeff.rat (59998311) 5000000,Coeff.rat (29651799) 10000000,Coeff.rat (6391081) 10000000],![Coeff.rat (39522589) 10000000,Coeff.rat (35847883) 10000000,Coeff.rat (1619537) 2500000,Coeff.rat (1263929) 312500,Coeff.rat (316981) 1000000]]
    ![![Coeff.rat (9462653) 2500000,Coeff.rat (877459) 250000,Coeff.rat (622601) 10000000,Coeff.rat (272711) 5000000,Coeff.rat (5903869) 1250000],![Coeff.rat (11591553) 5000000,Coeff.rat (23802551) 10000000,Coeff.rat (48911137) 10000000,Coeff.rat (31677) 625000,Coeff.rat (11453451) 5000000],![Coeff.rat (30239171) 10000000,Coeff.rat (25345833) 10000000,Coeff.rat (10299299) 2500000,Coeff.rat (127497) 2500000,Coeff.rat (12085791) 10000000],![Coeff.rat (36251541) 10000000,Coeff.rat (2242303) 500000,Coeff.rat (252483) 5000000,Coeff.rat (2324591) 2000000,Coeff.rat (235961) 78125]]
  B := bySign
    ![![0,Coeff.rat (1917) 10000000,Coeff.rat (6381) 10000000,Coeff.rat (12897) 5000000,Coeff.rat (25937) 5000000],![0,Coeff.rat (1979) 500000,Coeff.rat (367) 2000000,Coeff.rat (8257) 10000000,Coeff.rat (26821) 5000000],![0,Coeff.rat (6463) 1250000,Coeff.rat (73) 400000,Coeff.rat (4093) 10000000,Coeff.rat (70299) 10000000],![0,Coeff.rat (20517) 1000000,Coeff.rat (931) 5000000,Coeff.rat (931) 5000000,Coeff.rat (15659) 1000000]]
    ![![0,Coeff.rat (59) 312500,Coeff.rat (921) 5000000,Coeff.rat (1773) 10000000,Coeff.rat (11757) 10000000],![0,Coeff.rat (1807) 10000000,Coeff.rat (919) 5000000,Coeff.rat (57) 312500,Coeff.rat (163821) 10000000],![0,Coeff.rat (338159) 5000000,Coeff.rat (49) 312500,Coeff.rat (1317) 2000000,Coeff.rat (101479) 5000000],![0,Coeff.rat (5097) 10000000,Coeff.rat (879) 5000000,Coeff.rat (7677) 10000000,Coeff.rat (6343) 1000000]]
  E := bySign
    ![![Coeff.rat (172711) 5000000,Coeff.rat (382431) 10000000,Coeff.rat (425661) 10000000,Coeff.rat (80727) 2000000,Coeff.rat (836809) 10000000],![Coeff.rat (148599) 5000000,Coeff.rat (34333) 1250000,Coeff.rat (965823) 10000000,Coeff.rat (2321) 2000000,Coeff.rat (557369) 10000000],![Coeff.rat (49489) 10000000,Coeff.rat (132973) 10000000,Coeff.rat (14013) 1250000,Coeff.rat (32587) 2000000,Coeff.rat (417097) 5000000],![Coeff.rat (293443) 10000000,Coeff.rat (567591) 10000000,Coeff.rat (831713) 10000000,Coeff.rat (26451) 625000,Coeff.rat (113791) 1000000]]
    ![![Coeff.rat (66501) 2000000,Coeff.rat (266721) 10000000,Coeff.rat (643127) 5000000,Coeff.rat (1413) 2000000,Coeff.rat (191251) 1250000],![Coeff.rat (39993) 1250000,Coeff.rat (459837) 10000000,Coeff.rat (552373) 10000000,Coeff.rat (458931) 10000000,Coeff.rat (592671) 5000000],![Coeff.rat (1231) 2500000,Coeff.rat (105929) 10000000,Coeff.rat (48661) 5000000,Coeff.rat (10743) 625000,Coeff.rat (349279) 2500000],![Coeff.rat (37603) 1250000,Coeff.rat (412163) 10000000,Coeff.rat (62513) 2500000,Coeff.rat (630237) 5000000,Coeff.rat (944479) 10000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (5758589) 2000000,Coeff.rat (32218059) 5000000],![Coeff.rat (2497) 10000000,Coeff.rat (777) 2000000],![Coeff.rat (1447) 5000000,Coeff.rat (3429) 10000000],![Coeff.rat (1939) 10000000,Coeff.rat (523) 1250000]]
    ![![Coeff.rat (1011363) 500000,Coeff.rat (45063581) 10000000],![Coeff.rat (1939) 10000000,Coeff.rat (11949) 5000000],![Coeff.rat (493) 2000000,Coeff.rat (2283) 5000000],![Coeff.rat (187) 625000,Coeff.rat (3531) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (1489) 5000000,Coeff.rat (7007) 10000000],![Coeff.rat (2489) 10000000,Coeff.rat (977) 2500000],![Coeff.rat (519) 2000000,Coeff.rat (3367) 10000000],![Coeff.rat (243) 1250000,Coeff.rat (2409) 10000000]]
    ![![Coeff.rat (69) 312500,Coeff.rat (1957) 5000000],![Coeff.rat (77) 400000,Coeff.rat (11227) 10000000],![Coeff.rat (607) 2500000,Coeff.rat (6481) 5000000],![Coeff.rat (1507) 5000000,Coeff.rat (443) 1250000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (299905241) 10000000
  delta := Coeff.rat (45461773) 10000000
  scale := Coeff.rat (3560871) 5000000

def model21_3 := packModel frame21_3 schur21_3 curve21_3 bounds21

theorem squares21_3 : model21_3.Squares :=
  pack_squares good21_3 frame21_3_axes

def models21 : Fin 4 → Model := ![model21_0,model21_1,model21_2,model21_3]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.squares21_0
#print axioms KuramotoCore.Round12.SmallArc.squares21_1
#print axioms KuramotoCore.Round12.SmallArc.squares21_2
#print axioms KuramotoCore.Round12.SmallArc.squares21_3
