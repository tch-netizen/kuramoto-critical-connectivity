import SmallModelPack
import SmallSchur10

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open SmallSign

def bounds10 : Bounds where
  x0 := ![Coeff.rat (500000000000001) 500000000000000,Coeff.rat (250677007468751) 500000000000000,Coeff.rat (-458867133299999) 500000000000000,Coeff.rat (-162642289999999) 500000000000000]
  x1 := ![Coeff.rat (268020445675001) 500000000000000,Coeff.rat (478160573750001) 500000000000000,Coeff.rat (-190846687624999) 500000000000000,Coeff.rat (-412642289999999) 500000000000000]
  y1 := ![Coeff.rat (500000003777699) 1000000000000000,Coeff.rat (43678857500001) 500000000000000,Coeff.rat (-124999998111151) 250000000000000,Coeff.rat (1) 500000000000000]
  y3 := ![Coeff.rat (10000000047581) 20000000000000,Coeff.rat (1) 500000000000000,Coeff.rat (-499999995241903) 1000000000000000,Coeff.rat (43678857500001) 500000000000000]
  i1 := Coeff.rat (1045673835853543) 1000000000000000
  i3 := Coeff.rat (108964003676661) 100000000000000

def frame10_0 : Frame := ⟨Coeff.rat (5842739) 5000000,Coeff.rat (4157261) 5000000,![Coeff.rat (1394263) 5842739,Coeff.rat (-7690268) 5842739,Coeff.rat (1868025) 5842739,Coeff.rat (6387151) 5842739],![Coeff.rat (6048989) 4157261,Coeff.rat (-94777) 4157261,Coeff.rat (-6554223) 4157261,Coeff.rat (-3463955) 8314522]⟩

theorem frame10_0_axes : frame10_0.axes=axes10_0 := by
  norm_num [frame10_0,Frame.axes,axes10_0]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve10_0 : Curve where
  right := bySign
    ![![Coeff.rat (1871477) 625000,Coeff.rat (1703001) 625000,Coeff.rat (58813259) 10000000,Coeff.rat (19377) 312500,Coeff.rat (1952241) 2000000],![Coeff.rat (19443431) 10000000,Coeff.rat (17179847) 10000000,Coeff.rat (26787) 15625,Coeff.rat (631769) 10000000,Coeff.rat (13727799) 5000000],![Coeff.rat (9375121) 10000000,Coeff.rat (4729049) 5000000,Coeff.rat (3238253) 5000000,Coeff.rat (125699) 2500000,Coeff.rat (25992353) 10000000],![Coeff.rat (73363757) 10000000,Coeff.rat (14151877) 2000000,Coeff.rat (42276339) 5000000,Coeff.rat (507543) 10000000,Coeff.rat (1978651) 2500000]]
    ![![Coeff.rat (14574087) 5000000,Coeff.rat (27829079) 10000000,Coeff.rat (14467341) 5000000,Coeff.rat (107767) 2000000,Coeff.rat (593871) 2500000],![Coeff.rat (19854537) 10000000,Coeff.rat (2699453) 1250000,Coeff.rat (8827191) 2500000,Coeff.rat (257861) 5000000,Coeff.rat (504193) 10000000],![Coeff.rat (1027393) 1000000,Coeff.rat (963111) 1000000,Coeff.rat (12409169) 10000000,Coeff.rat (37263663) 10000000,Coeff.rat (4434111) 10000000],![Coeff.rat (17709509) 2500000,Coeff.rat (95759927) 10000000,Coeff.rat (861627) 10000000,Coeff.rat (1227159) 5000000,Coeff.rat (2486699) 10000000]]
  left := bySign
    ![![Coeff.rat (564517) 625000,Coeff.rat (8912237) 10000000,Coeff.rat (122331) 2000000,Coeff.rat (6122443) 2500000,Coeff.rat (1216339) 10000000],![Coeff.rat (20671091) 10000000,Coeff.rat (11038583) 5000000,Coeff.rat (1166659) 500000,Coeff.rat (7232783) 5000000,Coeff.rat (186013) 1250000],![Coeff.rat (7866719) 2500000,Coeff.rat (5880927) 2000000,Coeff.rat (277731) 100000,Coeff.rat (127799) 2500000,Coeff.rat (251917) 5000000],![Coeff.rat (57174209) 5000000,Coeff.rat (46628687) 5000000,Coeff.rat (1721163) 10000000,Coeff.rat (2964543) 10000000,Coeff.rat (1045443) 2500000]]
    ![![Coeff.rat (1612639) 2000000,Coeff.rat (7720643) 10000000,Coeff.rat (7445821) 10000000,Coeff.rat (507863) 10000000,Coeff.rat (9169821) 10000000],![Coeff.rat (20143993) 10000000,Coeff.rat (2099689) 1000000,Coeff.rat (3131459) 5000000,Coeff.rat (503047) 10000000,Coeff.rat (40660797) 10000000],![Coeff.rat (32302643) 10000000,Coeff.rat (16545967) 5000000,Coeff.rat (42053543) 10000000,Coeff.rat (25862813) 10000000,Coeff.rat (19042537) 10000000],![Coeff.rat (23416297) 2000000,Coeff.rat (29960713) 2500000,Coeff.rat (116921063) 10000000,Coeff.rat (66469) 1250000,Coeff.rat (3113543) 10000000]]
  B := bySign
    ![![0,Coeff.rat (71) 625000,Coeff.rat (281) 2500000,Coeff.rat (547) 5000000,Coeff.rat (11039) 10000000],![0,Coeff.rat (1483) 10000000,Coeff.rat (1121) 10000000,Coeff.rat (197) 2000000,Coeff.rat (58439) 10000000],![0,Coeff.rat (227) 2000000,Coeff.rat (603) 5000000,Coeff.rat (21) 156250,Coeff.rat (5677) 5000000],![0,Coeff.rat (521) 5000000,Coeff.rat (2663) 10000000,Coeff.rat (34931) 5000000,Coeff.rat (133) 125000]]
    ![![0,Coeff.rat (513) 5000000,Coeff.rat (133) 1250000,Coeff.rat (607) 5000000,Coeff.rat (71) 62500],![0,Coeff.rat (3101) 2000000,Coeff.rat (1441) 10000000,Coeff.rat (69) 500000,Coeff.rat (5677) 5000000],![0,Coeff.rat (1027) 10000000,Coeff.rat (1039) 10000000,Coeff.rat (103) 1000000,Coeff.rat (5513) 5000000],![0,Coeff.rat (8477) 5000000,Coeff.rat (12803) 10000000,Coeff.rat (31727) 5000000,Coeff.rat (10741) 10000000]]
  E := bySign
    ![![Coeff.rat (246757) 10000000,Coeff.rat (62531) 2000000,Coeff.rat (50271) 2000000,Coeff.rat (47143) 1250000,Coeff.rat (315043) 10000000],![Coeff.rat (60651) 2500000,Coeff.rat (245387) 10000000,Coeff.rat (203209) 10000000,Coeff.rat (9571) 250000,Coeff.rat (473839) 10000000],![Coeff.rat (2997) 10000000,Coeff.rat (31) 625000,Coeff.rat (567) 10000000,Coeff.rat (2920209) 10000000,Coeff.rat (115447) 125000],![Coeff.rat (116303) 2500000,Coeff.rat (742659) 10000000,Coeff.rat (509069) 10000000,Coeff.rat (11972027) 10000000,Coeff.rat (1960399) 10000000]]
    ![![Coeff.rat (75913) 2000000,Coeff.rat (58921) 10000000,Coeff.rat (43259) 5000000,Coeff.rat (157481) 1000000,Coeff.rat (320497) 10000000],![Coeff.rat (323741) 10000000,Coeff.rat (478433) 10000000,Coeff.rat (17621) 1250000,Coeff.rat (1601) 5000000,Coeff.rat (229031) 625000],![Coeff.rat (21131) 5000000,Coeff.rat (132587) 5000000,Coeff.rat (123901) 10000000,Coeff.rat (12457) 5000000,Coeff.rat (71773) 2000000],![Coeff.rat (441501) 10000000,Coeff.rat (26627) 625000,Coeff.rat (49069) 2000000,Coeff.rat (139423) 500000,Coeff.rat (33743) 500000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (2207) 10000000,Coeff.rat (301) 1250000],![Coeff.rat (407) 5000000,Coeff.rat (547) 2500000],![Coeff.rat (121) 500000,Coeff.rat (1281) 5000000],![Coeff.rat (1731) 10000000,Coeff.rat (2163) 10000000]]
    ![![Coeff.rat (123) 625000,Coeff.rat (141) 625000],![Coeff.rat (49) 2000000,Coeff.rat (331) 2000000],![Coeff.rat (1099) 5000000,Coeff.rat (2253) 10000000],![Coeff.rat (21) 10000000,Coeff.rat (449) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (16428313) 10000000,Coeff.rat (2778477) 1250000],![Coeff.rat (1403) 10000000,Coeff.rat (2647) 2500000],![Coeff.rat (35843) 78125,Coeff.rat (12361941) 10000000],![Coeff.rat (1729) 10000000,Coeff.rat (2021) 1250000]]
    ![![Coeff.rat (5909) 2500000,Coeff.rat (481) 1000000],![Coeff.rat (73027479) 10000000,Coeff.rat (89995997) 10000000],![Coeff.rat (28055061) 5000000,Coeff.rat (1405321) 312500],![Coeff.rat (21) 10000000,Coeff.rat (59) 1250000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (290630099) 10000000
  delta := Coeff.rat (27901) 2000000
  scale := Coeff.rat (2642619) 2000000

def model10_0 := packModel frame10_0 schur10_0 curve10_0 bounds10

theorem squares10_0 : model10_0.Squares :=
  pack_squares good10_0 frame10_0_axes

def frame10_1 : Frame := ⟨Coeff.rat (10046363) 10000000,Coeff.rat (9953637) 10000000,![Coeff.rat (1584907) 10046363,Coeff.rat (-14018186) 10046363,Coeff.rat (641457) 10046363,Coeff.rat (12693155) 10046363],![Coeff.rat (4731749) 3317879,Coeff.rat (-2522261) 9953637,Coeff.rat (-2645581) 3317879,Coeff.rat (-3225527) 9953637]⟩

theorem frame10_1_axes : frame10_1.axes=axes10_1 := by
  norm_num [frame10_1,Frame.axes,axes10_1]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve10_1 : Curve where
  right := bySign
    ![![Coeff.rat (11470503) 5000000,Coeff.rat (21301411) 10000000,Coeff.rat (19234521) 10000000,Coeff.rat (134231) 2500000,Coeff.rat (16945787) 10000000],![Coeff.rat (23327559) 10000000,Coeff.rat (45555923) 10000000,Coeff.rat (18006533) 5000000,Coeff.rat (61753) 1000000,Coeff.rat (1903039) 1250000],![Coeff.rat (108367) 62500,Coeff.rat (29338603) 10000000,Coeff.rat (502617) 10000000,Coeff.rat (502643) 10000000,Coeff.rat (13640527) 10000000],![Coeff.rat (2416469) 625000,Coeff.rat (63857409) 10000000,Coeff.rat (39206141) 10000000,Coeff.rat (141127) 2500000,Coeff.rat (13161227) 10000000]]
    ![![Coeff.rat (22105619) 10000000,Coeff.rat (1595571) 625000,Coeff.rat (4135893) 2000000,Coeff.rat (17426227) 10000000,Coeff.rat (352459) 2000000],![Coeff.rat (19772773) 10000000,Coeff.rat (25189167) 10000000,Coeff.rat (6975703) 5000000,Coeff.rat (554131) 5000000,Coeff.rat (291249) 1000000],![Coeff.rat (34182389) 10000000,Coeff.rat (3190817) 500000,Coeff.rat (125457) 2500000,Coeff.rat (956143) 10000000,Coeff.rat (2637327) 10000000],![Coeff.rat (10203227) 2500000,Coeff.rat (46392363) 10000000,Coeff.rat (256407) 5000000,Coeff.rat (6742323) 10000000,Coeff.rat (443333) 2000000]]
  left := bySign
    ![![Coeff.rat (7838651) 5000000,Coeff.rat (15870553) 10000000,Coeff.rat (4871) 2000,Coeff.rat (184459) 1250000,Coeff.rat (2007629) 10000000],![Coeff.rat (27151233) 10000000,Coeff.rat (5187861) 2500000,Coeff.rat (6951251) 2000000,Coeff.rat (9468011) 5000000,Coeff.rat (227801) 1250000],![Coeff.rat (28846339) 10000000,Coeff.rat (42597929) 10000000,Coeff.rat (25127) 500000,Coeff.rat (473781) 1000000,Coeff.rat (2648169) 10000000],![Coeff.rat (5064121) 2500000,Coeff.rat (1389493) 10000000,Coeff.rat (20984543) 5000000,Coeff.rat (3099389) 10000000,Coeff.rat (770069) 2500000]]
    ![![Coeff.rat (16583083) 10000000,Coeff.rat (4772427) 5000000,Coeff.rat (1812923) 1250000,Coeff.rat (147257) 2500000,Coeff.rat (15704651) 10000000],![Coeff.rat (25427707) 10000000,Coeff.rat (6670793) 2000000,Coeff.rat (9152119) 10000000,Coeff.rat (32539) 625000,Coeff.rat (9454421) 5000000],![Coeff.rat (306891) 125000,Coeff.rat (19894923) 10000000,Coeff.rat (3048301) 10000000,Coeff.rat (721917) 10000000,Coeff.rat (16752191) 10000000],![Coeff.rat (6948739) 2000000,Coeff.rat (32068923) 10000000,Coeff.rat (252517) 5000000,Coeff.rat (255913) 5000000,Coeff.rat (5040851) 5000000]]
  B := bySign
    ![![0,Coeff.rat (1149) 10000000,Coeff.rat (29) 250000,Coeff.rat (39529) 10000000,Coeff.rat (5599) 5000000],![0,Coeff.rat (311) 2500000,Coeff.rat (181) 2000000,Coeff.rat (279) 2500000,Coeff.rat (10883) 10000000],![0,Coeff.rat (581) 5000000,Coeff.rat (1173) 10000000,Coeff.rat (37) 312500,Coeff.rat (429) 400000],![0,Coeff.rat (43) 400000,Coeff.rat (9869) 10000000,Coeff.rat (101529) 10000000,Coeff.rat (167) 156250]]
    ![![0,Coeff.rat (73) 2500000,Coeff.rat (269) 5000000,Coeff.rat (957) 10000000,Coeff.rat (1389) 1250000],![0,Coeff.rat (567) 5000000,Coeff.rat (117) 1000000,Coeff.rat (27497) 10000000,Coeff.rat (10687) 10000000],![0,Coeff.rat (1001) 10000000,Coeff.rat (881) 10000000,Coeff.rat (817) 10000000,Coeff.rat (10691) 10000000],![0,Coeff.rat (151) 1250000,Coeff.rat (741) 5000000,Coeff.rat (1821) 1000000,Coeff.rat (10837) 10000000]]
  E := bySign
    ![![Coeff.rat (5361) 1250000,Coeff.rat (8549) 2500000,Coeff.rat (442057) 2500000,Coeff.rat (54907) 10000000,Coeff.rat (39657) 10000000],![Coeff.rat (9559) 2000000,Coeff.rat (7063) 1000000,Coeff.rat (1263) 625000,Coeff.rat (38783) 1250000,Coeff.rat (675009) 10000000],![Coeff.rat (32117) 2000000,Coeff.rat (6337) 2500000,Coeff.rat (62571) 156250,Coeff.rat (2796917) 10000000,Coeff.rat (82401) 2500000],![Coeff.rat (301077) 10000000,Coeff.rat (230393) 10000000,Coeff.rat (1165771) 10000000,Coeff.rat (10911) 250000,Coeff.rat (320223) 5000000]]
    ![![Coeff.rat (701) 100000,Coeff.rat (49461) 5000000,Coeff.rat (10933) 1250000,Coeff.rat (751) 2500000,Coeff.rat (78407) 1250000],![Coeff.rat (1887) 312500,Coeff.rat (20639) 5000000,Coeff.rat (140357) 625000,Coeff.rat (1521863) 2500000,Coeff.rat (67657) 5000000],![Coeff.rat (6021) 400000,Coeff.rat (206857) 10000000,Coeff.rat (393777) 5000000,Coeff.rat (7496093) 10000000,Coeff.rat (798791) 10000000],![Coeff.rat (312327) 10000000,Coeff.rat (31671) 5000000,Coeff.rat (6825323) 10000000,Coeff.rat (375133) 5000000,Coeff.rat (212511) 2500000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (3311) 10000000,Coeff.rat (1327) 5000000],![Coeff.rat (537) 2500000,Coeff.rat (2249) 10000000],![Coeff.rat (667) 2500000,Coeff.rat (167) 625000],![Coeff.rat (8531) 2500000,Coeff.rat (229) 1000000]]
    ![![Coeff.rat (1297) 5000000,Coeff.rat (81) 312500],![Coeff.rat (47) 31250,Coeff.rat (2939) 2500000],![Coeff.rat (6069) 5000000,Coeff.rat (8679) 5000000],![Coeff.rat (167) 625000,Coeff.rat (489) 2000000]]
  eta1 := bySign
    ![![Coeff.rat (6689) 10000000,Coeff.rat (3149) 2500000],![Coeff.rat (1003) 5000000,Coeff.rat (563) 2500000],![Coeff.rat (2647) 10000000,Coeff.rat (83) 312500],![Coeff.rat (7587) 5000000,Coeff.rat (26847) 10000000]]
    ![![Coeff.rat (627) 2500000,Coeff.rat (2561) 10000000],![Coeff.rat (927) 1250000,Coeff.rat (5033) 10000000],![Coeff.rat (1647) 625000,Coeff.rat (9599) 2500000],![Coeff.rat (271) 1000000,Coeff.rat (2519) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (130493541) 10000000
  delta := Coeff.rat (22911) 5000000
  scale := Coeff.rat (11023287) 10000000

def model10_1 := packModel frame10_1 schur10_1 curve10_1 bounds10

theorem squares10_1 : model10_1.Squares :=
  pack_squares good10_1 frame10_1_axes

def frame10_2 : Frame := starFrame

theorem frame10_2_axes : frame10_2.axes=axes10_2 := starFrame_axes

def curve10_2 : Curve where
  right := bySign
    ![![starFlat,Coeff.rat (652469) 400000,Coeff.rat (15262367) 10000000,Coeff.rat (3376069) 10000000,Coeff.rat (24507419) 10000000],![Coeff.rat (9) 4,Coeff.rat (6694417) 1000000,Coeff.rat (502259) 10000000,Coeff.rat (28971069) 5000000,Coeff.rat (11861571) 2500000],![Coeff.rat (7) 1,Coeff.rat (67199) 1250000,Coeff.rat (5625607) 10000000,Coeff.rat (273961) 5000000,Coeff.rat (134683) 2000000],![starSteep,Coeff.rat (3864523) 1000000,Coeff.rat (21001293) 5000000,Coeff.rat (63291129) 10000000,Coeff.rat (23572013) 10000000]]
    ![![starFlat,Coeff.rat (9934283) 5000000,Coeff.rat (1060123) 500000,Coeff.rat (16933633) 10000000,Coeff.rat (157261) 625000],![Coeff.rat (6) 5,Coeff.rat (3769131) 5000000,Coeff.rat (15309443) 10000000,Coeff.rat (701047) 5000000,Coeff.rat (334077) 2000000],![Coeff.rat (7) 1,Coeff.rat (2999939) 250000,Coeff.rat (4799893) 400000,Coeff.rat (503033) 10000000,Coeff.rat (1755603) 5000000],![starSteep,Coeff.rat (33102347) 10000000,Coeff.rat (38772463) 10000000,Coeff.rat (65999191) 10000000,Coeff.rat (185137) 2000000]]
  left := bySign
    ![![starFlat,Coeff.rat (4046871) 2000000,Coeff.rat (19713519) 10000000,Coeff.rat (11409233) 10000000,Coeff.rat (4019891) 10000000],![starSteep,Coeff.rat (847323) 250000,Coeff.rat (36483741) 10000000,Coeff.rat (27572529) 10000000,Coeff.rat (40503) 250000],![Coeff.rat (7) 1,Coeff.rat (59969947) 5000000,Coeff.rat (502501) 10000000,Coeff.rat (50277) 1000000,Coeff.rat (759781) 2000000],![Coeff.rat (6) 5,Coeff.rat (496393) 625000,Coeff.rat (11314151) 10000000,Coeff.rat (167291) 2000000,Coeff.rat (62089) 625000]]
    ![![starFlat,Coeff.rat (16527921) 10000000,Coeff.rat (14424997) 10000000,Coeff.rat (4252187) 10000000,Coeff.rat (604839) 312500],![starSteep,Coeff.rat (39227813) 10000000,Coeff.rat (39342999) 10000000,Coeff.rat (58677221) 10000000,Coeff.rat (799423) 500000],![Coeff.rat (7) 1,Coeff.rat (125747) 2500000,Coeff.rat (251507) 5000000,Coeff.rat (7311809) 2500000,Coeff.rat (100603) 2000000],![Coeff.rat (9) 4,Coeff.rat (37963293) 10000000,Coeff.rat (11997449) 1000000,Coeff.rat (32695659) 5000000,Coeff.rat (22488913) 10000000]]
  B := bySign
    ![![0,Coeff.rat (2827) 250000,Coeff.rat (269) 5000000,Coeff.rat (8171) 10000000,Coeff.rat (25057) 10000000],![0,Coeff.rat (3115917) 10000000,Coeff.rat (533) 5000000,Coeff.rat (257) 2000000,Coeff.rat (2269) 2000000],![0,Coeff.rat (579) 5000000,Coeff.rat (1351) 10000000,Coeff.rat (709) 5000000,Coeff.rat (159719) 10000000],![0,Coeff.rat (2634107) 5000000,Coeff.rat (543) 5000000,Coeff.rat (7247) 5000000,Coeff.rat (1369) 1250000]]
    ![![0,Coeff.rat (8799) 5000000,Coeff.rat (287) 2000000,Coeff.rat (1217) 10000000,Coeff.rat (2271) 2000000],![0,Coeff.rat (4578471) 5000000,Coeff.rat (1101) 2000000,Coeff.rat (32357) 10000000,Coeff.rat (10889) 10000000],![0,Coeff.rat (27) 200000,Coeff.rat (1347) 10000000,Coeff.rat (1347) 10000000,Coeff.rat (2837) 2500000],![0,Coeff.rat (5642059) 10000000,Coeff.rat (1127) 10000000,Coeff.rat (569) 5000000,Coeff.rat (16117) 5000000]]
  E := bySign
    ![![Coeff.rat (43) 2000000,Coeff.rat (243) 10000000,Coeff.rat (2583) 10000000,Coeff.rat (1363) 2500000,Coeff.rat (2739) 1000000],![Coeff.rat (439) 10000000,Coeff.rat (1676463) 2500000,Coeff.rat (81) 625000,Coeff.rat (163) 2000000,Coeff.rat (668967) 5000000],![Coeff.rat (2916843) 10000000,Coeff.rat (3834143) 10000000,Coeff.rat (4713) 5000000,Coeff.rat (7427999) 5000000,Coeff.rat (1346029) 10000000],![Coeff.rat (128849) 10000000,Coeff.rat (269) 5000000,Coeff.rat (547) 10000000,Coeff.rat (1773299) 2000000,Coeff.rat (199469) 1000000]]
    ![![Coeff.rat (533) 10000000,Coeff.rat (541) 10000000,Coeff.rat (452633) 10000000,Coeff.rat (547) 5000000,Coeff.rat (245291) 5000000],![Coeff.rat (859) 1000000,Coeff.rat (24953) 10000000,Coeff.rat (1596763) 10000000,Coeff.rat (32031) 10000000,Coeff.rat (15589) 1250000],![Coeff.rat (289991) 1000000,Coeff.rat (3742543) 10000000,Coeff.rat (249) 2500000,Coeff.rat (171) 2500000,Coeff.rat (69357) 400000],![Coeff.rat (579) 10000000,Coeff.rat (71) 1250000,Coeff.rat (283) 5000000,Coeff.rat (3033831) 2500000,Coeff.rat (365927) 1250000]]
  taper := ![true,true,false,true]
  eta0 := bySign
    ![![Coeff.rat (107) 10000000,Coeff.rat (13) 312500],![Coeff.rat (677) 2500000,Coeff.rat (2853) 10000000],![Coeff.rat (481) 2000000,Coeff.rat (2561) 10000000],![Coeff.rat (1217) 5000000,Coeff.rat (2367) 10000000]]
    ![![Coeff.rat (1107) 5000000,Coeff.rat (1169) 5000000],![Coeff.rat (2879) 2000000,Coeff.rat (12273) 10000000],![Coeff.rat (2897) 10000000,Coeff.rat (3017) 10000000],![Coeff.rat (2459) 10000000,Coeff.rat (2499) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (107) 10000000,Coeff.rat (83) 2000000],![Coeff.rat (2839) 10000000,Coeff.rat (173711) 1250000],![Coeff.rat (3697) 10000000,Coeff.rat (1329) 5000000],![Coeff.rat (487) 2000000,Coeff.rat (593) 2500000]]
    ![![Coeff.rat (2197) 10000000,Coeff.rat (291) 1250000],![Coeff.rat (3043) 5000000,Coeff.rat (2513) 5000000],![Coeff.rat (2977) 10000000,Coeff.rat (1513) 5000000],![Coeff.rat (493) 2000000,Coeff.rat (1) 4000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,Coeff.rat (21) 20,0,0]
  add3 := bySign
    ![0,0,0,Coeff.rat (21) 20]
    ![0,0,0,0]
  beta := Coeff.rat (40980639) 5000000
  delta := Coeff.rat (8386661) 2500000
  scale := Coeff.rat (1) 1

def model10_2 := packModel frame10_2 schur10_2 curve10_2 bounds10

theorem squares10_2 : model10_2.Squares :=
  pack_squares good10_2 frame10_2_axes

def frame10_3 : Frame := ⟨Coeff.rat (11123861) 10000000,Coeff.rat (8876139) 10000000,![Coeff.rat (716160) 11123861,Coeff.rat (-2021895) 1589123,Coeff.rat (3228042) 11123861,Coeff.rat (15010865) 11123861],![Coeff.rat (11633105) 8876139,Coeff.rat (1178401) 8876139,Coeff.rat (-4590695) 2958713,Coeff.rat (-597746) 8876139]⟩

theorem frame10_3_axes : frame10_3.axes=axes10_3 := by
  norm_num [frame10_3,Frame.axes,axes10_3]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve10_3 : Curve where
  right := bySign
    ![![Coeff.rat (2500561) 1000000,Coeff.rat (217061) 78125,Coeff.rat (19560653) 5000000,Coeff.rat (32073577) 10000000,Coeff.rat (2659143) 1250000],![Coeff.rat (68331113) 10000000,Coeff.rat (56045741) 10000000,Coeff.rat (125691) 2500000,Coeff.rat (502467) 10000000,Coeff.rat (3246511) 5000000],![Coeff.rat (1046197) 400000,Coeff.rat (21504823) 10000000,Coeff.rat (1171637) 2000000,Coeff.rat (19812537) 10000000,Coeff.rat (2245197) 1250000],![Coeff.rat (35739797) 10000000,Coeff.rat (8838029) 2500000,Coeff.rat (533519) 10000000,Coeff.rat (301461) 5000000,Coeff.rat (6867217) 10000000]]
    ![![Coeff.rat (21342701) 10000000,Coeff.rat (9567499) 5000000,Coeff.rat (23042439) 10000000,Coeff.rat (1403853) 10000000,Coeff.rat (47127) 250000],![Coeff.rat (9944181) 5000000,Coeff.rat (7358023) 5000000,Coeff.rat (7801051) 2500000,Coeff.rat (403689) 2500000,Coeff.rat (1967089) 10000000],![Coeff.rat (10692081) 5000000,Coeff.rat (1191551) 625000,Coeff.rat (26037517) 10000000,Coeff.rat (2972701) 10000000,Coeff.rat (378709) 1000000],![Coeff.rat (10951523) 2500000,Coeff.rat (30637863) 5000000,Coeff.rat (55039863) 10000000,Coeff.rat (83743) 400000,Coeff.rat (464113) 2000000]]
  left := bySign
    ![![Coeff.rat (8320229) 5000000,Coeff.rat (565967) 400000,Coeff.rat (8811097) 10000000,Coeff.rat (36747141) 10000000,Coeff.rat (2803213) 10000000],![Coeff.rat (2034827) 625000,Coeff.rat (46423919) 10000000,Coeff.rat (150113) 2500000,Coeff.rat (383421) 2000000,Coeff.rat (2824647) 10000000],![Coeff.rat (13959381) 5000000,Coeff.rat (5024647) 1250000,Coeff.rat (12405829) 10000000,Coeff.rat (132243) 2500000,Coeff.rat (847499) 2500000],![Coeff.rat (99927) 20000,Coeff.rat (5069531) 625000,Coeff.rat (328729) 2500000,Coeff.rat (1344429) 2500000,Coeff.rat (1114171) 2500000]]
    ![![Coeff.rat (1256869) 625000,Coeff.rat (21370947) 10000000,Coeff.rat (247659) 100000,Coeff.rat (113531) 2000000,Coeff.rat (2227987) 2000000],![Coeff.rat (13824027) 5000000,Coeff.rat (21498177) 10000000,Coeff.rat (336191) 200000,Coeff.rat (1955297) 5000000,Coeff.rat (25947363) 10000000],![Coeff.rat (508907) 625000,Coeff.rat (9962863) 10000000,Coeff.rat (8168301) 10000000,Coeff.rat (654713) 10000000,Coeff.rat (8688867) 5000000],![Coeff.rat (5137133) 1250000,Coeff.rat (10715629) 2500000,Coeff.rat (102034277) 10000000,Coeff.rat (22397) 400000,Coeff.rat (4902731) 10000000]]
  B := bySign
    ![![0,Coeff.rat (381) 10000000,Coeff.rat (481) 10000000,Coeff.rat (501) 10000000,Coeff.rat (5333) 5000000],![0,Coeff.rat (1127) 10000000,Coeff.rat (271) 2500000,Coeff.rat (4407) 1000000,Coeff.rat (2141) 2000000],![0,Coeff.rat (3749) 2500000,Coeff.rat (1159) 10000000,Coeff.rat (1273) 10000000,Coeff.rat (25041) 10000000],![0,Coeff.rat (51) 500000,Coeff.rat (1063) 10000000,Coeff.rat (138387) 10000000,Coeff.rat (2123) 2000000]]
    ![![0,Coeff.rat (1069) 10000000,Coeff.rat (137) 1250000,Coeff.rat (3537) 1000000,Coeff.rat (1343) 1250000],![0,Coeff.rat (1393) 10000000,Coeff.rat (1089) 10000000,Coeff.rat (11) 100000,Coeff.rat (10703) 10000000],![0,Coeff.rat (639) 5000000,Coeff.rat (1159) 10000000,Coeff.rat (1911) 10000000,Coeff.rat (1879) 1250000],![0,Coeff.rat (61983) 2500000,Coeff.rat (51) 400000,Coeff.rat (57781) 10000000,Coeff.rat (5327) 5000000]]
  E := bySign
    ![![Coeff.rat (503) 2000000,Coeff.rat (20651) 2500000,Coeff.rat (107837) 10000000,Coeff.rat (25357) 10000000,Coeff.rat (422477) 10000000],![Coeff.rat (2137) 200000,Coeff.rat (196397) 2500000,Coeff.rat (3428913) 2500000,Coeff.rat (7311057) 10000000,Coeff.rat (1145949) 10000000],![Coeff.rat (77309) 5000000,Coeff.rat (6701) 1250000,Coeff.rat (99933) 1250000,Coeff.rat (3780813) 5000000,Coeff.rat (158921) 5000000],![Coeff.rat (7041) 1250000,Coeff.rat (297) 10000000,Coeff.rat (2642699) 2500000,Coeff.rat (48701) 125000,Coeff.rat (1466661) 10000000]]
    ![![Coeff.rat (1503) 5000000,Coeff.rat (26223) 2500000,Coeff.rat (66641) 2500000,Coeff.rat (90717) 5000000,Coeff.rat (43409) 10000000],![Coeff.rat (567) 80000,Coeff.rat (137023) 10000000,Coeff.rat (33891) 5000000,Coeff.rat (7831) 625000,Coeff.rat (82817) 2500000],![Coeff.rat (4609) 312500,Coeff.rat (240899) 5000000,Coeff.rat (20449) 625000,Coeff.rat (10109) 2000000,Coeff.rat (18319) 1250000],![Coeff.rat (6029) 1000000,Coeff.rat (16783) 2500000,Coeff.rat (157) 16000,Coeff.rat (127631) 5000000,Coeff.rat (1996789) 10000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (917) 5000000,Coeff.rat (171) 1250000],![Coeff.rat (447) 2500000,Coeff.rat (2227) 10000000],![Coeff.rat (3) 2500000,Coeff.rat (321) 10000000],![Coeff.rat (311) 2000000,Coeff.rat (979) 5000000]]
    ![![Coeff.rat (2491) 10000000,Coeff.rat (2297) 10000000],![Coeff.rat (87) 5000000,Coeff.rat (537) 2500000],![Coeff.rat (2227) 10000000,Coeff.rat (2323) 10000000],![Coeff.rat (1) 625000,Coeff.rat (97) 5000000]]
  eta1 := bySign
    ![![Coeff.rat (203931) 200000,Coeff.rat (3321) 10000000],![Coeff.rat (1189) 5000000,Coeff.rat (1113) 5000000],![Coeff.rat (13) 10000000,Coeff.rat (321) 10000000],![Coeff.rat (113) 625000,Coeff.rat (203) 1000000]]
    ![![Coeff.rat (617) 2500000,Coeff.rat (1137) 5000000],![Coeff.rat (27803819) 5000000,Coeff.rat (83996873) 10000000],![Coeff.rat (24756637) 10000000,Coeff.rat (65431) 10000000],![Coeff.rat (91) 10000000,Coeff.rat (553) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (9758823) 1250000
  delta := Coeff.rat (180633) 10000000
  scale := Coeff.rat (6395437) 5000000

def model10_3 := packModel frame10_3 schur10_3 curve10_3 bounds10

theorem squares10_3 : model10_3.Squares :=
  pack_squares good10_3 frame10_3_axes

def models10 : Fin 4 → Model := ![model10_0,model10_1,model10_2,model10_3]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.squares10_0
#print axioms KuramotoCore.Round12.SmallArc.squares10_1
#print axioms KuramotoCore.Round12.SmallArc.squares10_2
#print axioms KuramotoCore.Round12.SmallArc.squares10_3
