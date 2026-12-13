import SmallModelPack
import SmallSchur23

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open SmallSign

def bounds23 : Bounds where
  x0 := ![Coeff.rat (502708029875001) 500000000000000,Coeff.rat (268020445675001) 500000000000000,Coeff.rat (-453613116374999) 500000000000000,Coeff.rat (-153164189187499) 500000000000000]
  x1 := ![Coeff.rat (251354014937501) 500000000000000,Coeff.rat (124363503354167) 125000000000000,Coeff.rat (-202259101437499) 500000000000000,Coeff.rat (-404518204124999) 500000000000000]
  y1 := ![Coeff.rat (125000000606093) 250000000000000,Coeff.rat (48830446901263) 500000000000000,Coeff.rat (-499999995151259) 1000000000000000,Coeff.rat (1) 500000000000000]
  y3 := ![Coeff.rat (500000002686763) 1000000000000000,Coeff.rat (1) 500000000000000,Coeff.rat (-124999998656619) 250000000000000,Coeff.rat (48830446901263) 500000000000000]
  i1 := Coeff.rat (108964003676661) 100000000000000
  i3 := Coeff.rat (1102260895795291) 1000000000000000

def frame23_0 : Frame := ⟨Coeff.rat (2135341) 2500000,Coeff.rat (2864659) 2500000,![Coeff.rat (12505) 8541364,Coeff.rat (-12608785) 8541364,Coeff.rat (885905) 8541364,Coeff.rat (6474491) 4270682],![Coeff.rat (15476925) 11458636,Coeff.rat (-125444) 409237,Coeff.rat (-2722985) 2864659,Coeff.rat (-3292421) 11458636]⟩

theorem frame23_0_axes : frame23_0.axes=axes23_0 := by
  norm_num [frame23_0,Frame.axes,axes23_0]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve23_0 : Curve where
  right := bySign
    ![![Coeff.rat (18255333) 10000000,Coeff.rat (16053693) 10000000,Coeff.rat (2341219) 2000000,Coeff.rat (502063) 10000000,Coeff.rat (32600361) 10000000],![Coeff.rat (227443) 156250,Coeff.rat (3022647) 2000000,Coeff.rat (1563747) 1000000,Coeff.rat (945983) 10000000,Coeff.rat (3667487) 5000000],![Coeff.rat (28590203) 5000000,Coeff.rat (864271) 10000000,Coeff.rat (890653) 400000,Coeff.rat (76013) 1250000,Coeff.rat (14873371) 10000000],![Coeff.rat (36069571) 10000000,Coeff.rat (296149) 200000,Coeff.rat (91347753) 10000000,Coeff.rat (258489) 5000000,Coeff.rat (700099) 625000]]
    ![![Coeff.rat (9729671) 5000000,Coeff.rat (4822923) 2500000,Coeff.rat (7053963) 2500000,Coeff.rat (194323) 500000,Coeff.rat (1230769) 10000000],![Coeff.rat (7373147) 10000000,Coeff.rat (6123) 100000,Coeff.rat (4820317) 2500000,Coeff.rat (13791) 100000,Coeff.rat (2509333) 10000000],![Coeff.rat (119538327) 10000000,Coeff.rat (59925233) 5000000,Coeff.rat (77004633) 10000000,Coeff.rat (314123) 5000000,Coeff.rat (740747) 5000000],![Coeff.rat (33863581) 10000000,Coeff.rat (5575939) 2500000,Coeff.rat (1285621) 312500,Coeff.rat (520187) 400000,Coeff.rat (502081) 10000000]]
  left := bySign
    ![![Coeff.rat (3765117) 2000000,Coeff.rat (2406307) 1000000,Coeff.rat (25703567) 10000000,Coeff.rat (502341) 10000000,Coeff.rat (5087043) 10000000],![Coeff.rat (7844013) 2500000,Coeff.rat (29908013) 10000000,Coeff.rat (28861081) 10000000,Coeff.rat (15383279) 10000000,Coeff.rat (2041219) 10000000],![Coeff.rat (119664723) 10000000,Coeff.rat (59989501) 5000000,Coeff.rat (299359) 5000000,Coeff.rat (216259) 2000000,Coeff.rat (17913) 100000],![Coeff.rat (3297611) 5000000,Coeff.rat (3599599) 5000000,Coeff.rat (139061) 200000,Coeff.rat (12101673) 10000000,Coeff.rat (2761983) 10000000]]
    ![![Coeff.rat (1985067) 1000000,Coeff.rat (9522551) 5000000,Coeff.rat (2440649) 2000000,Coeff.rat (128951) 2500000,Coeff.rat (498181) 200000],![Coeff.rat (33165313) 10000000,Coeff.rat (36184589) 10000000,Coeff.rat (54006491) 10000000,Coeff.rat (1381377) 1000000,Coeff.rat (5954727) 5000000],![Coeff.rat (5947811) 1250000,Coeff.rat (46309457) 10000000,Coeff.rat (6092667) 2500000,Coeff.rat (140139) 2500000,Coeff.rat (17339467) 10000000],![Coeff.rat (6937133) 5000000,Coeff.rat (55113219) 10000000,Coeff.rat (287423) 5000000,Coeff.rat (47412807) 5000000,Coeff.rat (30607849) 10000000]]
  B := bySign
    ![![0,Coeff.rat (3091) 10000000,Coeff.rat (931) 10000000,Coeff.rat (37) 400000,Coeff.rat (5463) 5000000],![0,Coeff.rat (5369) 10000000,Coeff.rat (613) 1000000,Coeff.rat (3181) 10000000,Coeff.rat (46831) 5000000],![0,Coeff.rat (239) 2500000,Coeff.rat (2301) 5000000,Coeff.rat (20417) 10000000,Coeff.rat (54311) 10000000],![0,Coeff.rat (867) 5000000,Coeff.rat (1693) 5000000,Coeff.rat (1489) 1250000,Coeff.rat (118711) 10000000]]
    ![![0,Coeff.rat (1253) 2500000,Coeff.rat (1113) 10000000,Coeff.rat (1011) 2500000,Coeff.rat (45261) 10000000],![0,Coeff.rat (593) 5000000,Coeff.rat (679) 1250000,Coeff.rat (30433) 10000000,Coeff.rat (39909) 5000000],![0,Coeff.rat (211) 5000000,Coeff.rat (901) 10000000,Coeff.rat (2767) 5000000,Coeff.rat (28183) 5000000],![0,Coeff.rat (93) 1000000,Coeff.rat (243) 2500000,Coeff.rat (933) 10000000,Coeff.rat (10927) 10000000]]
  E := bySign
    ![![Coeff.rat (1297) 50000,Coeff.rat (64369) 2500000,Coeff.rat (37897) 1000000,Coeff.rat (93) 2000000,Coeff.rat (1035567) 10000000],![Coeff.rat (13929) 500000,Coeff.rat (210631) 5000000,Coeff.rat (16231) 1250000,Coeff.rat (278979) 2000000,Coeff.rat (28621) 500000],![Coeff.rat (449) 500000,Coeff.rat (1789) 250000,Coeff.rat (1613339) 10000000,Coeff.rat (3823171) 10000000,Coeff.rat (2943091) 10000000],![Coeff.rat (42941) 2500000,Coeff.rat (11553) 625000,Coeff.rat (266191) 10000000,Coeff.rat (37487) 1000000,Coeff.rat (89923) 1250000]]
    ![![Coeff.rat (16209) 625000,Coeff.rat (311513) 10000000,Coeff.rat (38493) 1000000,Coeff.rat (953) 1250000,Coeff.rat (2453) 25000],![Coeff.rat (299161) 10000000,Coeff.rat (77903) 2500000,Coeff.rat (949) 625000,Coeff.rat (1894089) 10000000,Coeff.rat (107951) 2000000],![Coeff.rat (1028933) 10000000,Coeff.rat (43521) 2000000,Coeff.rat (255829) 10000000,Coeff.rat (21519) 2000000,Coeff.rat (1692959) 5000000],![Coeff.rat (188877) 10000000,Coeff.rat (43627) 2000000,Coeff.rat (1299) 1000000,Coeff.rat (1407) 5000000,Coeff.rat (1034783) 1000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (11249693) 1250000,Coeff.rat (44998651) 5000000],![Coeff.rat (44999171) 5000000,Coeff.rat (89997163) 10000000],![Coeff.rat (18658067) 5000000,Coeff.rat (1743) 10000000],![Coeff.rat (89998561) 10000000,Coeff.rat (84564227) 10000000]]
    ![![Coeff.rat (5624929) 625000,Coeff.rat (89997083) 10000000],![Coeff.rat (89998969) 10000000,Coeff.rat (8999803) 1000000],![Coeff.rat (15431321) 5000000,Coeff.rat (12349) 10000000],![Coeff.rat (89998513) 10000000,Coeff.rat (89997503) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (611) 5000000,Coeff.rat (7) 62500],![Coeff.rat (291) 5000000,Coeff.rat (71) 625000],![Coeff.rat (211) 5000000,Coeff.rat (127) 1250000],![Coeff.rat (547) 10000000,Coeff.rat (42459) 78125]]
    ![![Coeff.rat (53) 1250000,Coeff.rat (263) 2500000],![Coeff.rat (119) 10000000,Coeff.rat (179) 2000000],![Coeff.rat (104801) 10000000,Coeff.rat (8059) 5000000],![Coeff.rat (187) 2000000,Coeff.rat (1077) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (109600877) 5000000
  delta := Coeff.rat (44419883) 10000000
  scale := Coeff.rat (3069293) 2000000

def model23_0 := packModel frame23_0 schur23_0 curve23_0 bounds23

theorem squares23_0 : model23_0.Squares :=
  pack_squares good23_0 frame23_0_axes

def frame23_1 : Frame := ⟨Coeff.rat (10047333) 10000000,Coeff.rat (9952667) 10000000,![Coeff.rat (795509) 3349111,Coeff.rat (-4717309) 3349111,Coeff.rat (1022482) 10047333,Coeff.rat (12829366) 10047333],![Coeff.rat (13984477) 9952667,Coeff.rat (-2635445) 9952667,Coeff.rat (-12793467) 9952667,Coeff.rat (-4808159) 9952667]⟩

theorem frame23_1_axes : frame23_1.axes=axes23_1 := by
  norm_num [frame23_1,Frame.axes,axes23_1]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve23_1 : Curve where
  right := bySign
    ![![Coeff.rat (24403063) 10000000,Coeff.rat (12185711) 5000000,Coeff.rat (4998309) 2000000,Coeff.rat (6313) 125000,Coeff.rat (11342993) 5000000],![Coeff.rat (16254993) 10000000,Coeff.rat (12780243) 10000000,Coeff.rat (502107) 10000000,Coeff.rat (5612047) 1250000,Coeff.rat (46253457) 10000000],![Coeff.rat (20304749) 10000000,Coeff.rat (35170451) 10000000,Coeff.rat (5049) 62500,Coeff.rat (292703) 5000000,Coeff.rat (6261111) 10000000],![Coeff.rat (59537791) 10000000,Coeff.rat (91868569) 10000000,Coeff.rat (46877781) 10000000,Coeff.rat (501463) 10000000,Coeff.rat (213523) 312500]]
    ![![Coeff.rat (23354381) 10000000,Coeff.rat (25304151) 10000000,Coeff.rat (24424127) 10000000,Coeff.rat (44927) 625000,Coeff.rat (253031) 2000000],![Coeff.rat (2049581) 1250000,Coeff.rat (8065491) 5000000,Coeff.rat (7827183) 2500000,Coeff.rat (758177) 10000000,Coeff.rat (1023437) 5000000],![Coeff.rat (28003649) 2500000,Coeff.rat (7638) 78125,Coeff.rat (47363761) 5000000,Coeff.rat (586571) 10000000,Coeff.rat (2416849) 5000000],![Coeff.rat (48562471) 10000000,Coeff.rat (55529357) 10000000,Coeff.rat (13199) 200000,Coeff.rat (261051) 2000000,Coeff.rat (2039619) 10000000]]
  left := bySign
    ![![Coeff.rat (1595507) 1250000,Coeff.rat (4618433) 5000000,Coeff.rat (11980493) 5000000,Coeff.rat (113179) 2000000,Coeff.rat (493843) 5000000],![Coeff.rat (229673) 100000,Coeff.rat (21226249) 10000000,Coeff.rat (24320669) 10000000,Coeff.rat (8776749) 10000000,Coeff.rat (251037) 5000000],![Coeff.rat (24974543) 5000000,Coeff.rat (651571) 125000,Coeff.rat (657837) 10000000,Coeff.rat (718517) 5000000,Coeff.rat (6857431) 10000000],![Coeff.rat (4839213) 5000000,Coeff.rat (11695559) 10000000,Coeff.rat (34524517) 10000000,Coeff.rat (364667) 5000000,Coeff.rat (3958217) 10000000]]
    ![![Coeff.rat (5038151) 5000000,Coeff.rat (182633) 250000,Coeff.rat (8509011) 10000000,Coeff.rat (252713) 5000000,Coeff.rat (17253001) 10000000],![Coeff.rat (2750957) 1250000,Coeff.rat (2116447) 1000000,Coeff.rat (3564841) 2000000,Coeff.rat (126873) 2500000,Coeff.rat (2415573) 1000000],![Coeff.rat (5038461) 1000000,Coeff.rat (10661613) 1250000,Coeff.rat (125231) 2500000,Coeff.rat (251829) 5000000,Coeff.rat (2321921) 10000000],![Coeff.rat (10144831) 2000000,Coeff.rat (30139769) 10000000,Coeff.rat (93161) 1250000,Coeff.rat (276131) 5000000,Coeff.rat (2819311) 5000000]]
  B := bySign
    ![![0,Coeff.rat (5043) 10000000,Coeff.rat (267) 2500000,Coeff.rat (3701) 10000000,Coeff.rat (32921) 10000000],![0,Coeff.rat (233) 2500000,Coeff.rat (929) 10000000,Coeff.rat (37) 400000,Coeff.rat (2731) 2500000],![0,Coeff.rat (891) 5000000,Coeff.rat (1551) 2500000,Coeff.rat (4057) 1250000,Coeff.rat (827) 100000],![0,Coeff.rat (299) 5000000,Coeff.rat (1537) 10000000,Coeff.rat (1123) 10000000,Coeff.rat (9481) 5000000]]
    ![![0,Coeff.rat (237) 2500000,Coeff.rat (323) 2500000,Coeff.rat (4291) 5000000,Coeff.rat (40203) 10000000],![0,Coeff.rat (20859) 400000,Coeff.rat (531) 5000000,Coeff.rat (2287) 2000000,Coeff.rat (39259) 5000000],![0,Coeff.rat (599) 10000000,Coeff.rat (497) 5000000,Coeff.rat (1753) 5000000,Coeff.rat (99843) 5000000],![0,Coeff.rat (427) 2000000,Coeff.rat (5927) 10000000,Coeff.rat (329) 125000,Coeff.rat (63701) 10000000]]
  E := bySign
    ![![Coeff.rat (81827) 2500000,Coeff.rat (183847) 5000000,Coeff.rat (76933) 5000000,Coeff.rat (949363) 10000000,Coeff.rat (425629) 10000000],![Coeff.rat (331667) 10000000,Coeff.rat (122719) 2500000,Coeff.rat (8993) 5000000,Coeff.rat (5317) 10000000,Coeff.rat (1727901) 5000000],![Coeff.rat (627) 2500000,Coeff.rat (41943) 10000000,Coeff.rat (1891881) 1250000,Coeff.rat (3153) 200000,Coeff.rat (111821) 2500000],![Coeff.rat (283657) 5000000,Coeff.rat (119691) 10000000,Coeff.rat (14877) 625000,Coeff.rat (7880683) 5000000,Coeff.rat (9907) 100000]]
    ![![Coeff.rat (141073) 2500000,Coeff.rat (251) 5000000,Coeff.rat (442147) 5000000,Coeff.rat (3993) 2500000,Coeff.rat (732521) 10000000],![Coeff.rat (2329) 78125,Coeff.rat (120759) 2000000,Coeff.rat (124501) 10000000,Coeff.rat (225781) 1250000,Coeff.rat (64239) 1000000],![Coeff.rat (43341) 10000000,Coeff.rat (178147) 10000000,Coeff.rat (111023) 10000000,Coeff.rat (716057) 1250000,Coeff.rat (496887) 10000000],![Coeff.rat (18047) 400000,Coeff.rat (18827) 5000000,Coeff.rat (1153633) 1250000,Coeff.rat (2903671) 10000000,Coeff.rat (128887) 2500000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (50314159) 10000000,Coeff.rat (273) 1250000],![Coeff.rat (6980803) 1000000,Coeff.rat (1983) 10000000],![Coeff.rat (639) 1250000,Coeff.rat (907) 5000000],![Coeff.rat (2812447) 312500,Coeff.rat (17999771) 2000000]]
    ![![Coeff.rat (44998649) 5000000,Coeff.rat (89997209) 10000000],![Coeff.rat (22309) 10000000,Coeff.rat (6873) 10000000],![Coeff.rat (22498627) 2500000,Coeff.rat (879) 1250000],![Coeff.rat (751) 2500000,Coeff.rat (67) 500000]]
  eta1 := bySign
    ![![Coeff.rat (19827677) 5000000,Coeff.rat (599) 2500000],![Coeff.rat (2354637) 10000000,Coeff.rat (2073) 10000000],![Coeff.rat (233) 5000000,Coeff.rat (271) 2000000],![Coeff.rat (651) 10000000,Coeff.rat (99) 2000000]]
    ![![Coeff.rat (1117) 10000000,Coeff.rat (571) 5000000],![Coeff.rat (16801) 10000000,Coeff.rat (3957) 10000000],![Coeff.rat (4333) 10000000,Coeff.rat (15347) 10000000],![Coeff.rat (683) 5000000,Coeff.rat (1501) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (299998347) 10000000
  delta := Coeff.rat (31181) 10000000
  scale := Coeff.rat (1761499) 1250000

def model23_1 := packModel frame23_1 schur23_1 curve23_1 bounds23

theorem squares23_1 : model23_1.Squares :=
  pack_squares good23_1 frame23_1_axes

def frame23_2 : Frame := ⟨Coeff.rat (10023361) 10000000,Coeff.rat (9976639) 10000000,![Coeff.rat (2022125) 10023361,Coeff.rat (-14140667) 10023361,Coeff.rat (2258790) 10023361,Coeff.rat (13526642) 10023361],![Coeff.rat (13893670) 9976639,Coeff.rat (-2609344) 9976639,Coeff.rat (-13559659) 9976639,Coeff.rat (-3462309) 9976639]⟩

theorem frame23_2_axes : frame23_2.axes=axes23_2 := by
  norm_num [frame23_2,Frame.axes,axes23_2]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve23_2 : Curve where
  right := bySign
    ![![Coeff.rat (2463501) 1250000,Coeff.rat (3574087) 2500000,Coeff.rat (10033437) 5000000,Coeff.rat (50971) 1000000,Coeff.rat (22938609) 10000000],![Coeff.rat (2420363) 2000000,Coeff.rat (10554987) 10000000,Coeff.rat (125521) 2500000,Coeff.rat (18198859) 10000000,Coeff.rat (44076091) 10000000],![Coeff.rat (25876497) 5000000,Coeff.rat (740223) 625000,Coeff.rat (870481) 10000000,Coeff.rat (594027) 5000000,Coeff.rat (1864609) 10000000],![Coeff.rat (116649) 25000,Coeff.rat (16269477) 2500000,Coeff.rat (1200631) 312500,Coeff.rat (37988223) 5000000,Coeff.rat (21833) 15625]]
    ![![Coeff.rat (10239453) 5000000,Coeff.rat (2664999) 1250000,Coeff.rat (20725553) 10000000,Coeff.rat (5638719) 5000000,Coeff.rat (174059) 2000000],![Coeff.rat (8822483) 10000000,Coeff.rat (269473) 312500,Coeff.rat (12437739) 5000000,Coeff.rat (666109) 10000000,Coeff.rat (543113) 5000000],![Coeff.rat (23945583) 2000000,Coeff.rat (29156241) 10000000,Coeff.rat (7154559) 625000,Coeff.rat (46043) 625000,Coeff.rat (4455249) 5000000],![Coeff.rat (42978619) 10000000,Coeff.rat (10278733) 2500000,Coeff.rat (34100693) 10000000,Coeff.rat (20083) 400000,Coeff.rat (1948647) 5000000]]
  left := bySign
    ![![Coeff.rat (7887409) 5000000,Coeff.rat (18350597) 10000000,Coeff.rat (2203973) 1250000,Coeff.rat (7221041) 10000000,Coeff.rat (340529) 2500000],![Coeff.rat (220006) 78125,Coeff.rat (23413563) 10000000,Coeff.rat (30390081) 10000000,Coeff.rat (659881) 10000000,Coeff.rat (47413) 625000],![Coeff.rat (99713511) 10000000,Coeff.rat (3461307) 2000000,Coeff.rat (534369) 10000000,Coeff.rat (413751) 1000000,Coeff.rat (37053) 100000],![Coeff.rat (4510917) 5000000,Coeff.rat (6342511) 5000000,Coeff.rat (1022253) 1250000,Coeff.rat (13237147) 2000000,Coeff.rat (1834329) 5000000]]
    ![![Coeff.rat (14516643) 10000000,Coeff.rat (12420019) 10000000,Coeff.rat (2906793) 5000000,Coeff.rat (2485019) 2500000,Coeff.rat (19803459) 10000000],![Coeff.rat (28458249) 10000000,Coeff.rat (32907637) 10000000,Coeff.rat (8861931) 2500000,Coeff.rat (502443) 10000000,Coeff.rat (4382771) 2000000],![Coeff.rat (521999) 80000,Coeff.rat (26056869) 2500000,Coeff.rat (7499333) 625000,Coeff.rat (802) 15625,Coeff.rat (166641) 1000000],![Coeff.rat (1042801) 500000,Coeff.rat (433596) 78125,Coeff.rat (62791) 1250000,Coeff.rat (502083) 10000000,Coeff.rat (14727751) 10000000]]
  B := bySign
    ![![0,Coeff.rat (12523) 5000000,Coeff.rat (63) 625000,Coeff.rat (931) 10000000,Coeff.rat (6997) 1250000],![0,Coeff.rat (929) 10000000,Coeff.rat (39) 400000,Coeff.rat (2291) 10000000,Coeff.rat (10897) 5000000],![0,Coeff.rat (2009) 10000000,Coeff.rat (1759) 2500000,Coeff.rat (12957) 10000000,Coeff.rat (19029) 10000000],![0,Coeff.rat (14323) 10000000,Coeff.rat (1769) 5000000,Coeff.rat (1093) 10000000,Coeff.rat (2503) 2500000]]
    ![![0,Coeff.rat (97) 1000000,Coeff.rat (237) 2500000,Coeff.rat (93) 1000000,Coeff.rat (29689) 10000000],![0,Coeff.rat (6801) 5000000,Coeff.rat (23) 250000,Coeff.rat (563) 1250000,Coeff.rat (8981) 2500000],![0,Coeff.rat (23) 1250000,Coeff.rat (1373) 10000000,Coeff.rat (4683) 5000000,Coeff.rat (10937) 2500000],![0,Coeff.rat (37) 400000,Coeff.rat (923) 10000000,Coeff.rat (923) 10000000,Coeff.rat (5463) 5000000]]
  E := bySign
    ![![Coeff.rat (87003) 2500000,Coeff.rat (347137) 10000000,Coeff.rat (337387) 10000000,Coeff.rat (271959) 10000000,Coeff.rat (451109) 10000000],![Coeff.rat (309959) 10000000,Coeff.rat (69669) 2500000,Coeff.rat (205529) 5000000,Coeff.rat (917) 5000000,Coeff.rat (171791) 2000000],![Coeff.rat (1009) 2500000,Coeff.rat (827279) 1000000,Coeff.rat (17534877) 10000000,Coeff.rat (12003) 10000000,Coeff.rat (1954823) 10000000],![Coeff.rat (31929) 625000,Coeff.rat (53861) 1000000,Coeff.rat (86499) 10000000,Coeff.rat (3243047) 10000000,Coeff.rat (1330203) 10000000]]
    ![![Coeff.rat (387329) 10000000,Coeff.rat (145133) 5000000,Coeff.rat (537143) 10000000,Coeff.rat (13) 250000,Coeff.rat (245791) 2500000],![Coeff.rat (3349) 125000,Coeff.rat (304033) 10000000,Coeff.rat (603243) 10000000,Coeff.rat (421513) 10000000,Coeff.rat (36737) 500000],![Coeff.rat (1) 4000,Coeff.rat (207733) 10000000,Coeff.rat (2593) 100000,Coeff.rat (190939) 10000000,Coeff.rat (132509) 5000000],![Coeff.rat (31493) 625000,Coeff.rat (8773) 400000,Coeff.rat (1084119) 5000000,Coeff.rat (41) 625000,Coeff.rat (925471) 10000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (81654851) 10000000,Coeff.rat (419) 2000000],![Coeff.rat (51171299) 10000000,Coeff.rat (1001) 5000000],![Coeff.rat (159) 400000,Coeff.rat (1039) 5000000],![Coeff.rat (89998333) 10000000,Coeff.rat (89998831) 10000000]]
    ![![Coeff.rat (21821777) 2500000,Coeff.rat (2628423) 400000],![Coeff.rat (8521381) 10000000,Coeff.rat (431) 2000000],![Coeff.rat (643591) 312500,Coeff.rat (511) 625000],![Coeff.rat (50741677) 10000000,Coeff.rat (511) 2500000]]
  eta1 := bySign
    ![![Coeff.rat (1669019) 2000000,Coeff.rat (2171) 10000000],![Coeff.rat (8278457) 5000000,Coeff.rat (11900707) 10000000],![Coeff.rat (343) 2500000,Coeff.rat (2119) 10000000],![Coeff.rat (19) 312500,Coeff.rat (497) 10000000]]
    ![![Coeff.rat (201) 1000000,Coeff.rat (403) 2000000],![Coeff.rat (14439381) 10000000,Coeff.rat (211) 1000000],![Coeff.rat (7279) 2500000,Coeff.rat (5131) 2500000],![Coeff.rat (2041) 10000000,Coeff.rat (2053) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (299558709) 10000000
  delta := Coeff.rat (139) 10000000
  scale := Coeff.rat (16623681) 10000000

def model23_2 := packModel frame23_2 schur23_2 curve23_2 bounds23

theorem squares23_2 : model23_2.Squares :=
  pack_squares good23_2 frame23_2_axes

def frame23_3 : Frame := ⟨Coeff.rat (1004829) 1000000,Coeff.rat (995171) 1000000,![Coeff.rat (189869) 1674715,Coeff.rat (-1411738) 1004829,Coeff.rat (593606) 5024145,Coeff.rat (2587402) 1674715],![Coeff.rat (13745411) 9951710,Coeff.rat (-1442104) 4975855,Coeff.rat (-12643839) 9951710,Coeff.rat (-2341299) 9951710]⟩

theorem frame23_3_axes : frame23_3.axes=axes23_3 := by
  norm_num [frame23_3,Frame.axes,axes23_3]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve23_3 : Curve where
  right := bySign
    ![![Coeff.rat (4228221) 2500000,Coeff.rat (4522433) 2500000,Coeff.rat (477847) 500000,Coeff.rat (51263) 1000000,Coeff.rat (22073907) 5000000],![Coeff.rat (9141157) 10000000,Coeff.rat (8638087) 10000000,Coeff.rat (502083) 10000000,Coeff.rat (23480947) 10000000,Coeff.rat (2195989) 500000],![Coeff.rat (84072307) 10000000,Coeff.rat (251053) 5000000,Coeff.rat (2465659) 10000000,Coeff.rat (1298299) 2500000,Coeff.rat (263811) 5000000],![Coeff.rat (19374077) 5000000,Coeff.rat (2683113) 1000000,Coeff.rat (100054831) 10000000,Coeff.rat (503173) 10000000,Coeff.rat (65133) 40000]]
    ![![Coeff.rat (3325281) 2000000,Coeff.rat (7713683) 5000000,Coeff.rat (6395213) 2000000,Coeff.rat (707037) 10000000,Coeff.rat (581979) 5000000],![Coeff.rat (6771821) 10000000,Coeff.rat (4439521) 5000000,Coeff.rat (503291) 10000000,Coeff.rat (5293139) 2000000,Coeff.rat (632227) 5000000],![Coeff.rat (119361491) 10000000,Coeff.rat (119786853) 10000000,Coeff.rat (25021) 500000,Coeff.rat (251809) 5000000,Coeff.rat (4154801) 10000000],![Coeff.rat (7987691) 2000000,Coeff.rat (10724567) 2500000,Coeff.rat (936009) 312500,Coeff.rat (37323551) 10000000,Coeff.rat (1191213) 10000000]]
  left := bySign
    ![![Coeff.rat (1020707) 500000,Coeff.rat (3389329) 2000000,Coeff.rat (32745729) 10000000,Coeff.rat (261761) 2500000,Coeff.rat (216677) 1250000],![Coeff.rat (35567413) 10000000,Coeff.rat (29445351) 10000000,Coeff.rat (4673503) 2000000,Coeff.rat (126784) 78125,Coeff.rat (920027) 10000000],![Coeff.rat (119972759) 10000000,Coeff.rat (119998333) 10000000,Coeff.rat (15641) 250000,Coeff.rat (648051) 5000000,Coeff.rat (478523) 2000000],![Coeff.rat (343437) 400000,Coeff.rat (9251671) 10000000,Coeff.rat (6759991) 5000000,Coeff.rat (396799) 400000,Coeff.rat (1617429) 5000000]]
    ![![Coeff.rat (2590943) 1250000,Coeff.rat (10952977) 5000000,Coeff.rat (7289747) 10000000,Coeff.rat (2232781) 5000000,Coeff.rat (21424221) 10000000],![Coeff.rat (33729433) 10000000,Coeff.rat (14799793) 5000000,Coeff.rat (53272849) 10000000,Coeff.rat (4036719) 2000000,Coeff.rat (4515357) 2000000],![Coeff.rat (44439571) 5000000,Coeff.rat (119758359) 10000000,Coeff.rat (14995181) 1250000,Coeff.rat (501643) 10000000,Coeff.rat (15689) 312500],![Coeff.rat (2998977) 2500000,Coeff.rat (45954713) 10000000,Coeff.rat (251041) 5000000,Coeff.rat (94250989) 10000000,Coeff.rat (8729037) 5000000]]
  B := bySign
    ![![0,Coeff.rat (2391) 2500000,Coeff.rat (3213) 10000000,Coeff.rat (9381) 5000000,Coeff.rat (26267) 5000000],![0,Coeff.rat (933) 10000000,Coeff.rat (463) 5000000,Coeff.rat (923) 10000000,Coeff.rat (657) 200000],![0,Coeff.rat (501) 5000000,Coeff.rat (4401) 10000000,Coeff.rat (27683) 10000000,Coeff.rat (75801) 10000000],![0,Coeff.rat (459) 1000000,Coeff.rat (5791) 10000000,Coeff.rat (5147) 10000000,Coeff.rat (30109) 2000000]]
    ![![0,Coeff.rat (18) 78125,Coeff.rat (1291) 10000000,Coeff.rat (497) 625000,Coeff.rat (35503) 10000000],![0,Coeff.rat (159) 312500,Coeff.rat (463) 5000000,Coeff.rat (231) 2500000,Coeff.rat (25401) 5000000],![0,Coeff.rat (33) 1250000,Coeff.rat (313) 5000000,Coeff.rat (877) 10000000,Coeff.rat (10923) 10000000],![0,Coeff.rat (41) 500000,Coeff.rat (921) 10000000,Coeff.rat (231) 2500000,Coeff.rat (4711) 1000000]]
  E := bySign
    ![![Coeff.rat (135293) 5000000,Coeff.rat (287399) 10000000,Coeff.rat (394523) 10000000,Coeff.rat (26397) 5000000,Coeff.rat (1223377) 10000000],![Coeff.rat (70477) 2500000,Coeff.rat (13923) 400000,Coeff.rat (7899) 10000000,Coeff.rat (467001) 5000000,Coeff.rat (673847) 10000000],![Coeff.rat (1379) 5000000,Coeff.rat (756813) 1250000,Coeff.rat (13108683) 10000000,Coeff.rat (15993) 5000000,Coeff.rat (734243) 2000000],![Coeff.rat (195417) 10000000,Coeff.rat (95823) 5000000,Coeff.rat (534771) 10000000,Coeff.rat (18967) 5000000,Coeff.rat (49063) 1250000]]
    ![![Coeff.rat (270857) 10000000,Coeff.rat (143171) 5000000,Coeff.rat (189247) 5000000,Coeff.rat (6353) 5000000,Coeff.rat (42019) 400000],![Coeff.rat (10811) 400000,Coeff.rat (363583) 10000000,Coeff.rat (3251) 2500000,Coeff.rat (396801) 2500000,Coeff.rat (92063) 2000000],![Coeff.rat (2501) 10000000,Coeff.rat (43) 5000000,Coeff.rat (140141) 10000000,Coeff.rat (36838651) 10000000,Coeff.rat (1845409) 10000000],![Coeff.rat (306479) 10000000,Coeff.rat (3547) 625000,Coeff.rat (17217) 5000000,Coeff.rat (832337) 2000000,Coeff.rat (2959809) 10000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (8999613) 1000000,Coeff.rat (44998587) 5000000],![Coeff.rat (44999063) 5000000,Coeff.rat (1847) 10000000],![Coeff.rat (1123) 2000000,Coeff.rat (937) 5000000],![Coeff.rat (44998991) 5000000,Coeff.rat (703108) 78125]]
    ![![Coeff.rat (17999707) 2000000,Coeff.rat (22499309) 2500000],![Coeff.rat (44998669) 5000000,Coeff.rat (8999743) 1000000],![Coeff.rat (89999543) 10000000,Coeff.rat (7791) 10000000],![Coeff.rat (17999707) 2000000,Coeff.rat (17999409) 2000000]]
  eta1 := bySign
    ![![Coeff.rat (837) 5000000,Coeff.rat (41) 312500],![Coeff.rat (307) 5000000,Coeff.rat (973) 5000000],![Coeff.rat (5367) 10000000,Coeff.rat (451) 2500000],![Coeff.rat (751) 10000000,Coeff.rat (913) 10000000]]
    ![![Coeff.rat (119) 2500000,Coeff.rat (9) 80000],![Coeff.rat (61) 10000000,Coeff.rat (1071) 10000000],![Coeff.rat (41) 10000000,Coeff.rat (839) 10000000],![Coeff.rat (209) 10000000,Coeff.rat (21) 200000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (57064213) 2500000
  delta := Coeff.rat (40843691) 10000000
  scale := Coeff.rat (6968931) 5000000

def model23_3 := packModel frame23_3 schur23_3 curve23_3 bounds23

theorem squares23_3 : model23_3.Squares :=
  pack_squares good23_3 frame23_3_axes

def models23 : Fin 4 → Model := ![model23_0,model23_1,model23_2,model23_3]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.squares23_0
#print axioms KuramotoCore.Round12.SmallArc.squares23_1
#print axioms KuramotoCore.Round12.SmallArc.squares23_2
#print axioms KuramotoCore.Round12.SmallArc.squares23_3
