import SmallModelPack
import SmallSchur12

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open SmallSign

def bounds12 : Bounds where
  x0 := ![Coeff.rat (502708029875001) 500000000000000,Coeff.rat (251354014937501) 500000000000000,Coeff.rat (-458867133299999) 500000000000000,Coeff.rat (-153164189187499) 500000000000000]
  x1 := ![Coeff.rat (268020445675001) 500000000000000,Coeff.rat (116810215230469) 125000000000000,Coeff.rat (-190846687624999) 500000000000000,Coeff.rat (-404518204124999) 500000000000000]
  y1 := ![Coeff.rat (500000003777699) 1000000000000000,Coeff.rat (48830446901263) 500000000000000,Coeff.rat (-124999998111151) 250000000000000,Coeff.rat (1) 500000000000000]
  y3 := ![Coeff.rat (125000000606093) 250000000000000,Coeff.rat (1) 500000000000000,Coeff.rat (-499999995151259) 1000000000000000,Coeff.rat (48830446901263) 500000000000000]
  i1 := Coeff.rat (500000000000001) 500000000000000
  i3 := Coeff.rat (108964003676661) 100000000000000

def frame12_0 : Frame := ⟨Coeff.rat (11810039) 10000000,Coeff.rat (8189961) 10000000,![Coeff.rat (92290) 380969,Coeff.rat (-15669716) 11810039,Coeff.rat (3875196) 11810039,Coeff.rat (12810268) 11810039],![Coeff.rat (11749825) 8189961,Coeff.rat (-196321) 2729987,Coeff.rat (-12992353) 8189961,Coeff.rat (-3682732) 8189961]⟩

theorem frame12_0_axes : frame12_0.axes=axes12_0 := by
  norm_num [frame12_0,Frame.axes,axes12_0]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve12_0 : Curve where
  right := bySign
    ![![Coeff.rat (6140963) 2500000,Coeff.rat (34088493) 10000000,Coeff.rat (45413249) 10000000,Coeff.rat (501151) 10000000,Coeff.rat (4938507) 5000000],![Coeff.rat (10667569) 5000000,Coeff.rat (3627061) 2000000,Coeff.rat (19076501) 10000000,Coeff.rat (15590587) 10000000,Coeff.rat (2200091) 1000000],![Coeff.rat (2325159) 2500000,Coeff.rat (13074361) 10000000,Coeff.rat (100259) 2000000,Coeff.rat (502077) 10000000,Coeff.rat (25601043) 5000000],![Coeff.rat (13358633) 2000000,Coeff.rat (21132237) 2000000,Coeff.rat (500799) 10000000,Coeff.rat (160049) 2500000,Coeff.rat (520509) 625000]]
    ![![Coeff.rat (27316351) 10000000,Coeff.rat (11989809) 5000000,Coeff.rat (29501331) 10000000,Coeff.rat (2731) 50000,Coeff.rat (1835711) 10000000],![Coeff.rat (10409429) 5000000,Coeff.rat (24889783) 10000000,Coeff.rat (3618057) 1000000,Coeff.rat (251079) 5000000,Coeff.rat (635883) 5000000],![Coeff.rat (6369731) 5000000,Coeff.rat (135463) 2500000,Coeff.rat (13438247) 2500000,Coeff.rat (171381) 100000,Coeff.rat (114379) 500000],![Coeff.rat (36180677) 5000000,Coeff.rat (11596177) 1250000,Coeff.rat (579051) 10000000,Coeff.rat (1223269) 10000000,Coeff.rat (2376427) 10000000]]
  left := bySign
    ![![Coeff.rat (3942793) 5000000,Coeff.rat (7327289) 10000000,Coeff.rat (7530513) 10000000,Coeff.rat (7311883) 10000000,Coeff.rat (919863) 10000000],![Coeff.rat (1055599) 500000,Coeff.rat (2454863) 1000000,Coeff.rat (9625409) 5000000,Coeff.rat (20352873) 10000000,Coeff.rat (193951) 1250000],![Coeff.rat (31041217) 10000000,Coeff.rat (13178511) 5000000,Coeff.rat (232523) 80000,Coeff.rat (69019) 1250000,Coeff.rat (91049) 1000000],![Coeff.rat (119999453) 10000000,Coeff.rat (296229) 5000000,Coeff.rat (100184277) 10000000,Coeff.rat (1989241) 5000000,Coeff.rat (3909917) 10000000]]
    ![![Coeff.rat (2134763) 2500000,Coeff.rat (1252749) 2000000,Coeff.rat (1554419) 2000000,Coeff.rat (500753) 10000000,Coeff.rat (9413147) 10000000],![Coeff.rat (23486127) 10000000,Coeff.rat (521351) 312500,Coeff.rat (8493) 8000,Coeff.rat (502149) 10000000,Coeff.rat (12884427) 5000000],![Coeff.rat (30396593) 10000000,Coeff.rat (8373579) 2500000,Coeff.rat (14766119) 5000000,Coeff.rat (127057) 2500000,Coeff.rat (8708979) 5000000],![Coeff.rat (119998661) 10000000,Coeff.rat (14999759) 1250000,Coeff.rat (14999763) 1250000,Coeff.rat (23999631) 2000000,Coeff.rat (116923) 312500]]
  B := bySign
    ![![0,Coeff.rat (231) 5000000,Coeff.rat (543) 10000000,Coeff.rat (189) 2500000,Coeff.rat (10317) 10000000],![0,Coeff.rat (2601) 2500000,Coeff.rat (301) 10000000,Coeff.rat (809) 5000000,Coeff.rat (2211) 2000000],![0,Coeff.rat (6903) 2500000,Coeff.rat (1237) 5000000,Coeff.rat (2623) 10000000,Coeff.rat (5749) 2000000],![0,Coeff.rat (411) 10000000,Coeff.rat (2027) 1250000,Coeff.rat (133629) 10000000,Coeff.rat (2037) 2000000]]
    ![![0,Coeff.rat (113) 5000000,Coeff.rat (129) 5000000,Coeff.rat (79) 2500000,Coeff.rat (5343) 5000000],![0,Coeff.rat (4413) 5000000,Coeff.rat (967) 10000000,Coeff.rat (963) 10000000,Coeff.rat (10393) 10000000],![0,Coeff.rat (441) 10000000,Coeff.rat (133) 5000000,Coeff.rat (47) 2500000,Coeff.rat (2543) 2500000],![0,Coeff.rat (4311) 5000000,Coeff.rat (1973) 5000000,Coeff.rat (27531) 10000000,Coeff.rat (5163) 5000000]]
  E := bySign
    ![![Coeff.rat (585351) 10000000,Coeff.rat (1611) 2500000,Coeff.rat (149) 500000,Coeff.rat (2701069) 10000000,Coeff.rat (426211) 10000000],![Coeff.rat (26811) 1000000,Coeff.rat (227787) 10000000,Coeff.rat (280977) 10000000,Coeff.rat (347157) 10000000,Coeff.rat (152867) 2500000],![Coeff.rat (14913) 2000000,Coeff.rat (127) 2500000,Coeff.rat (9) 312500,Coeff.rat (1188539) 2500000,Coeff.rat (1304567) 10000000],![Coeff.rat (259093) 5000000,Coeff.rat (38649) 10000000,Coeff.rat (164149) 625000,Coeff.rat (52011) 400000,Coeff.rat (2089409) 10000000]]
    ![![Coeff.rat (63677) 2500000,Coeff.rat (25077) 1000000,Coeff.rat (258347) 10000000,Coeff.rat (193347) 10000000,Coeff.rat (520181) 10000000],![Coeff.rat (348767) 10000000,Coeff.rat (48223) 1250000,Coeff.rat (68503) 2000000,Coeff.rat (101) 2000000,Coeff.rat (50677) 200000],![Coeff.rat (33763) 10000000,Coeff.rat (348359) 10000000,Coeff.rat (434763) 10000000,Coeff.rat (133519) 5000000,Coeff.rat (2585647) 10000000],![Coeff.rat (19423) 400000,Coeff.rat (22113) 10000000,Coeff.rat (613431) 2000000,Coeff.rat (456753) 2000000,Coeff.rat (510557) 10000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (593) 10000000,Coeff.rat (447) 5000000],![Coeff.rat (79) 10000000,Coeff.rat (9) 250000],![Coeff.rat (1079) 10000000,Coeff.rat (503) 5000000],![Coeff.rat (5781) 5000000,Coeff.rat (437) 2000000]]
    ![![Coeff.rat (1) 50000,Coeff.rat (207) 5000000],![Coeff.rat (597) 10000000,Coeff.rat (253) 2500000],![Coeff.rat (167) 10000000,Coeff.rat (297) 10000000],![Coeff.rat (1513) 10000000,Coeff.rat (183) 1250000]]
  eta1 := bySign
    ![![Coeff.rat (44999037) 5000000,Coeff.rat (89997241) 10000000],![Coeff.rat (2053781) 2500000,Coeff.rat (5001) 2500000],![Coeff.rat (22498241) 2500000,Coeff.rat (89997231) 10000000],![Coeff.rat (1879) 5000000,Coeff.rat (25281) 2500000]]
    ![![Coeff.rat (3435343) 2500000,Coeff.rat (5025151) 5000000],![Coeff.rat (89998377) 10000000,Coeff.rat (89997407) 10000000],![Coeff.rat (89999249) 10000000,Coeff.rat (44999561) 5000000],![Coeff.rat (757) 5000000,Coeff.rat (507) 2000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (14933411) 500000
  delta := Coeff.rat (481) 2000000
  scale := Coeff.rat (6596171) 5000000

def model12_0 := packModel frame12_0 schur12_0 curve12_0 bounds12

theorem squares12_0 : model12_0.Squares :=
  pack_squares good12_0 frame12_0_axes

def frame12_1 : Frame := ⟨Coeff.rat (5006683) 5000000,Coeff.rat (4993317) 5000000,![Coeff.rat (904671) 5006683,Coeff.rat (-6927682) 5006683,Coeff.rat (2566183) 10013366,Coeff.rat (6506756) 5006683],![Coeff.rat (223257) 158518,Coeff.rat (-60356) 237777,Coeff.rat (-8225659) 9986634,Coeff.rat (-2938813) 9986634]⟩

theorem frame12_1_axes : frame12_1.axes=axes12_1 := by
  norm_num [frame12_1,Frame.axes,axes12_1]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve12_1 : Curve where
  right := bySign
    ![![Coeff.rat (10368041) 5000000,Coeff.rat (9631993) 5000000,Coeff.rat (10737167) 5000000,Coeff.rat (504671) 10000000,Coeff.rat (17318643) 10000000],![Coeff.rat (14453529) 5000000,Coeff.rat (46599591) 10000000,Coeff.rat (8834941) 2000000,Coeff.rat (1615323) 1000000,Coeff.rat (1777907) 1250000],![Coeff.rat (12174879) 10000000,Coeff.rat (21074427) 10000000,Coeff.rat (321) 5000,Coeff.rat (110059) 2000000,Coeff.rat (1315793) 1000000],![Coeff.rat (44313103) 10000000,Coeff.rat (3553223) 625000,Coeff.rat (47151367) 10000000,Coeff.rat (32941) 625000,Coeff.rat (1416043) 1250000]]
    ![![Coeff.rat (11445491) 5000000,Coeff.rat (4801) 2000,Coeff.rat (10957971) 5000000,Coeff.rat (16880723) 10000000,Coeff.rat (698263) 5000000],![Coeff.rat (3975397) 2500000,Coeff.rat (7891427) 2500000,Coeff.rat (97713) 250000,Coeff.rat (1096711) 10000000,Coeff.rat (788601) 5000000],![Coeff.rat (42231791) 10000000,Coeff.rat (47449169) 10000000,Coeff.rat (24883) 250000,Coeff.rat (2920811) 10000000,Coeff.rat (1566019) 5000000],![Coeff.rat (43212579) 10000000,Coeff.rat (46852359) 10000000,Coeff.rat (4834771) 5000000,Coeff.rat (983327) 2500000,Coeff.rat (24031) 100000]]
  left := bySign
    ![![Coeff.rat (15753653) 10000000,Coeff.rat (7128761) 5000000,Coeff.rat (29076239) 10000000,Coeff.rat (2455263) 5000000,Coeff.rat (104151) 500000],![Coeff.rat (24863623) 10000000,Coeff.rat (5479877) 2500000,Coeff.rat (31316713) 10000000,Coeff.rat (26784867) 10000000,Coeff.rat (614701) 5000000],![Coeff.rat (15351381) 5000000,Coeff.rat (30313911) 10000000,Coeff.rat (501179) 10000000,Coeff.rat (501291) 10000000,Coeff.rat (28767) 125000],![Coeff.rat (17026421) 10000000,Coeff.rat (1576943) 1000000,Coeff.rat (37791623) 10000000,Coeff.rat (1004903) 5000000,Coeff.rat (3541367) 10000000]]
    ![![Coeff.rat (7630291) 5000000,Coeff.rat (11766161) 10000000,Coeff.rat (2647627) 2000000,Coeff.rat (2750007) 10000000,Coeff.rat (1968079) 1250000],![Coeff.rat (13459569) 5000000,Coeff.rat (28875773) 10000000,Coeff.rat (25603) 10000,Coeff.rat (20087) 400000,Coeff.rat (16584591) 10000000],![Coeff.rat (8444337) 5000000,Coeff.rat (3378741) 2000000,Coeff.rat (125179) 2500000,Coeff.rat (3913) 78125,Coeff.rat (16619119) 10000000],![Coeff.rat (14760827) 2500000,Coeff.rat (11855889) 2500000,Coeff.rat (515977) 10000000,Coeff.rat (514063) 10000000,Coeff.rat (9034613) 10000000]]
  B := bySign
    ![![0,Coeff.rat (2611) 5000000,Coeff.rat (1013) 10000000,Coeff.rat (1413) 2000000,Coeff.rat (2043) 2000000],![0,Coeff.rat (597) 5000000,Coeff.rat (893) 10000000,Coeff.rat (191) 2000000,Coeff.rat (649) 625000],![0,Coeff.rat (11) 200000,Coeff.rat (23) 400000,Coeff.rat (31) 400000,Coeff.rat (10323) 10000000],![0,Coeff.rat (41) 1250000,Coeff.rat (1329) 10000000,Coeff.rat (12849) 2000000,Coeff.rat (10137) 10000000]]
    ![![0,Coeff.rat (783) 2000000,Coeff.rat (1053) 10000000,Coeff.rat (971) 10000000,Coeff.rat (5131) 5000000],![0,Coeff.rat (253) 1250000,Coeff.rat (967) 10000000,Coeff.rat (241) 2500000,Coeff.rat (10421) 10000000],![0,Coeff.rat (337) 10000000,Coeff.rat (349) 10000000,Coeff.rat (30873) 10000000,Coeff.rat (10121) 10000000],![0,Coeff.rat (981) 10000000,Coeff.rat (363) 2500000,Coeff.rat (22483) 10000000,Coeff.rat (10227) 10000000]]
  E := bySign
    ![![Coeff.rat (6413) 5000000,Coeff.rat (24201) 2500000,Coeff.rat (10449) 2500000,Coeff.rat (527509) 5000000,Coeff.rat (48981) 10000000],![Coeff.rat (2549) 10000000,Coeff.rat (8717) 5000000,Coeff.rat (11571) 10000000,Coeff.rat (1133) 5000000,Coeff.rat (644381) 5000000],![Coeff.rat (82651) 5000000,Coeff.rat (2731171) 10000000,Coeff.rat (184339) 1000000,Coeff.rat (255333) 312500,Coeff.rat (491627) 10000000],![Coeff.rat (302679) 10000000,Coeff.rat (51847) 2000000,Coeff.rat (36449) 250000,Coeff.rat (2369597) 10000000,Coeff.rat (35927) 1250000]]
    ![![Coeff.rat (4859) 2000000,Coeff.rat (937) 500000,Coeff.rat (5813) 10000000,Coeff.rat (1063) 10000000,Coeff.rat (455653) 5000000],![Coeff.rat (1277) 5000000,Coeff.rat (33643) 10000000,Coeff.rat (8697) 5000000,Coeff.rat (8217473) 10000000,Coeff.rat (36867) 5000000],![Coeff.rat (251873) 10000000,Coeff.rat (1103543) 10000000,Coeff.rat (1833) 6250,Coeff.rat (613567) 1000000,Coeff.rat (166181) 2500000],![Coeff.rat (206891) 10000000,Coeff.rat (67159) 10000000,Coeff.rat (467277) 1000000,Coeff.rat (1612919) 5000000,Coeff.rat (111441) 1000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (397) 80000,Coeff.rat (667) 5000000],![Coeff.rat (2591) 2000000,Coeff.rat (1061) 2500000],![Coeff.rat (9) 25000,Coeff.rat (1079) 5000000],![Coeff.rat (25124519) 5000000,Coeff.rat (1357) 10000000]]
    ![![Coeff.rat (3219) 1250000,Coeff.rat (19) 100000],![Coeff.rat (1) 2000,Coeff.rat (2761) 5000000],![Coeff.rat (8069) 10000000,Coeff.rat (12633) 10000000],![Coeff.rat (1253) 10000000,Coeff.rat (237) 2000000]]
  eta1 := bySign
    ![![Coeff.rat (2210841) 1000000,Coeff.rat (15803) 10000000],![Coeff.rat (7261) 5000000,Coeff.rat (603) 1250000],![Coeff.rat (683) 2000000,Coeff.rat (2059) 10000000],![Coeff.rat (3701) 500000,Coeff.rat (11799) 2500000]]
    ![![Coeff.rat (20447293) 5000000,Coeff.rat (449) 2500000],![Coeff.rat (3113) 10000000,Coeff.rat (257) 625000],![Coeff.rat (18111) 10000000,Coeff.rat (289) 100000],![Coeff.rat (1119) 5000000,Coeff.rat (1521) 5000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (9339777) 1000000
  delta := Coeff.rat (10749) 10000000
  scale := Coeff.rat (537647) 500000

def model12_1 := packModel frame12_1 schur12_1 curve12_1 bounds12

theorem squares12_1 : model12_1.Squares :=
  pack_squares good12_1 frame12_1_axes

def frame12_2 : Frame := starFrame

theorem frame12_2_axes : frame12_2.axes=axes12_2 := starFrame_axes

def curve12_2 : Curve where
  right := bySign
    ![![starFlat,Coeff.rat (8178463) 5000000,Coeff.rat (14337741) 10000000,Coeff.rat (10282811) 10000000,Coeff.rat (12627071) 5000000],![Coeff.rat (9) 4,Coeff.rat (8870619) 1250000,Coeff.rat (502151) 10000000,Coeff.rat (88076697) 10000000,Coeff.rat (178763) 125000],![Coeff.rat (7) 1,Coeff.rat (250631) 5000000,Coeff.rat (11060543) 10000000,Coeff.rat (519773) 10000000,Coeff.rat (24759) 250000],![starSteep,Coeff.rat (7763121) 2000000,Coeff.rat (8665167) 2000000,Coeff.rat (12714903) 2000000,Coeff.rat (145319) 78125]]
    ![![starFlat,Coeff.rat (19974011) 10000000,Coeff.rat (20792427) 10000000,Coeff.rat (17434767) 10000000,Coeff.rat (460379) 2000000],![Coeff.rat (6) 5,Coeff.rat (3735747) 5000000,Coeff.rat (8071453) 5000000,Coeff.rat (834667) 5000000,Coeff.rat (660291) 2500000],![Coeff.rat (7) 1,Coeff.rat (119999311) 10000000,Coeff.rat (59999191) 5000000,Coeff.rat (502193) 10000000,Coeff.rat (252729) 1000000],![starSteep,Coeff.rat (33764271) 10000000,Coeff.rat (16765033) 5000000,Coeff.rat (92796161) 10000000,Coeff.rat (540587) 2000000]]
  left := bySign
    ![![starFlat,Coeff.rat (10067153) 5000000,Coeff.rat (19250919) 10000000,Coeff.rat (8914827) 5000000,Coeff.rat (1994437) 10000000],![starSteep,Coeff.rat (33600371) 10000000,Coeff.rat (7381231) 2000000,Coeff.rat (3473913) 1000000,Coeff.rat (1438137) 5000000],![Coeff.rat (7) 1,Coeff.rat (59959247) 5000000,Coeff.rat (707867) 10000000,Coeff.rat (1715533) 10000000,Coeff.rat (1558417) 5000000],![Coeff.rat (6) 5,Coeff.rat (745019) 1000000,Coeff.rat (210181) 156250,Coeff.rat (35549) 625000,Coeff.rat (2206623) 10000000]]
    ![![starFlat,Coeff.rat (16460541) 10000000,Coeff.rat (14147417) 10000000,Coeff.rat (302577) 625000,Coeff.rat (9508727) 5000000],![starSteep,Coeff.rat (489461) 125000,Coeff.rat (40313467) 10000000,Coeff.rat (8490781) 2000000,Coeff.rat (3642679) 2000000],![Coeff.rat (7) 1,Coeff.rat (100421) 2000000,Coeff.rat (7763973) 10000000,Coeff.rat (6853087) 5000000,Coeff.rat (62769) 1250000],![Coeff.rat (9) 4,Coeff.rat (688861) 200000,Coeff.rat (12923) 1250,Coeff.rat (107015997) 10000000,Coeff.rat (1863483) 1250000]]
  B := bySign
    ![![0,Coeff.rat (1620907) 10000000,Coeff.rat (649) 10000000,Coeff.rat (431) 5000000,Coeff.rat (10957) 10000000],![0,Coeff.rat (282247) 500000,Coeff.rat (481) 5000000,Coeff.rat (961) 10000000,Coeff.rat (137) 125000],![0,Coeff.rat (41) 625000,Coeff.rat (3491) 5000000,Coeff.rat (40843) 10000000,Coeff.rat (19597) 2000000],![0,Coeff.rat (2047967) 5000000,Coeff.rat (741) 10000000,Coeff.rat (2827) 10000000,Coeff.rat (13421) 10000000]]
    ![![0,Coeff.rat (1260699) 10000000,Coeff.rat (193) 2000000,Coeff.rat (481) 5000000,Coeff.rat (5481) 5000000],![0,Coeff.rat (4043393) 5000000,Coeff.rat (7949) 10000000,Coeff.rat (37803) 10000000,Coeff.rat (12199) 2500000],![0,Coeff.rat (193) 2000000,Coeff.rat (481) 5000000,Coeff.rat (961) 10000000,Coeff.rat (10963) 10000000],![0,Coeff.rat (2781211) 10000000,Coeff.rat (453) 5000000,Coeff.rat (959) 10000000,Coeff.rat (1073) 1000000]]
  E := bySign
    ![![Coeff.rat (53039) 2000000,Coeff.rat (309) 10000000,Coeff.rat (23) 625000,Coeff.rat (227) 5000000,Coeff.rat (830811) 10000000],![Coeff.rat (174793) 2500000,Coeff.rat (1134991) 2500000,Coeff.rat (481) 10000000,Coeff.rat (481) 10000000,Coeff.rat (421281) 5000000],![Coeff.rat (175499) 625000,Coeff.rat (30647) 5000000,Coeff.rat (3093507) 10000000,Coeff.rat (1227683) 2500000,Coeff.rat (395343) 2500000],![Coeff.rat (83) 5000000,Coeff.rat (1) 50000,Coeff.rat (418197) 5000000,Coeff.rat (97507) 10000000,Coeff.rat (95309) 10000000]]
    ![![Coeff.rat (13) 312500,Coeff.rat (481) 10000000,Coeff.rat (155317) 5000000,Coeff.rat (481) 10000000,Coeff.rat (79343) 1250000],![Coeff.rat (3297) 10000000,Coeff.rat (4539) 10000000,Coeff.rat (4985169) 5000000,Coeff.rat (5381) 1250000,Coeff.rat (1797) 78125],![Coeff.rat (289779) 1000000,Coeff.rat (909209) 2500000,Coeff.rat (1417) 10000000,Coeff.rat (123) 2000000,Coeff.rat (1179569) 5000000],![Coeff.rat (367) 10000000,Coeff.rat (79) 2000000,Coeff.rat (233) 5000000,Coeff.rat (2884877) 10000000,Coeff.rat (157929) 2000000]]
  taper := ![true,true,false,true]
  eta0 := bySign
    ![![Coeff.rat (525221) 10000000,Coeff.rat (1189) 10000000],![Coeff.rat (365279) 10000000,Coeff.rat (1111) 5000000],![Coeff.rat (1189) 10000000,Coeff.rat (1323) 10000000],![Coeff.rat (52673) 5000000,Coeff.rat (879) 10000000]]
    ![![Coeff.rat (50923) 1250000,Coeff.rat (111) 500000],![Coeff.rat (398257) 10000000,Coeff.rat (2827) 10000000],![Coeff.rat (421) 2000000,Coeff.rat (2161) 10000000],![Coeff.rat (233933) 10000000,Coeff.rat (1661) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (4827611) 1000000,Coeff.rat (11523117) 10000000],![Coeff.rat (959503) 1250000,Coeff.rat (1111) 5000000],![Coeff.rat (1269) 2500000,Coeff.rat (233) 1250000],![Coeff.rat (79469307) 10000000,Coeff.rat (7403) 10000000]]
    ![![Coeff.rat (40991977) 10000000,Coeff.rat (2217) 10000000],![Coeff.rat (8537433) 10000000,Coeff.rat (249) 625000],![Coeff.rat (219) 1000000,Coeff.rat (109) 500000],![Coeff.rat (12043343) 2000000,Coeff.rat (2229) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,Coeff.rat (21) 20,0,0]
  add3 := bySign
    ![0,0,0,Coeff.rat (21) 20]
    ![0,0,0,0]
  beta := Coeff.rat (8042993) 1000000
  delta := Coeff.rat (58391229) 10000000
  scale := Coeff.rat (1) 1

def model12_2 := packModel frame12_2 schur12_2 curve12_2 bounds12

theorem squares12_2 : model12_2.Squares :=
  pack_squares good12_2 frame12_2_axes

def frame12_3 : Frame := ⟨Coeff.rat (10015779) 10000000,Coeff.rat (9984221) 10000000,![Coeff.rat (212262) 3338593,Coeff.rat (-13984055) 10015779,Coeff.rat (-97031) 10015779,Coeff.rat (4673553) 3338593],![Coeff.rat (14130075) 9984221,Coeff.rat (-2563371) 9984221,Coeff.rat (-7285623) 9984221,Coeff.rat (-2470527) 9984221]⟩

theorem frame12_3_axes : frame12_3.axes=axes12_3 := by
  norm_num [frame12_3,Frame.axes,axes12_3]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve12_3 : Curve where
  right := bySign
    ![![Coeff.rat (1185993) 625000,Coeff.rat (1724931) 1000000,Coeff.rat (16461643) 10000000,Coeff.rat (4829219) 5000000,Coeff.rat (412463) 200000],![Coeff.rat (16656697) 5000000,Coeff.rat (42018479) 10000000,Coeff.rat (3825207) 1250000,Coeff.rat (258338) 78125,Coeff.rat (13433951) 10000000],![Coeff.rat (1288233) 625000,Coeff.rat (771337) 1250000,Coeff.rat (691999) 1250000,Coeff.rat (50453) 1000000,Coeff.rat (12809677) 10000000],![Coeff.rat (7696371) 2000000,Coeff.rat (3389719) 1000000,Coeff.rat (69599843) 10000000,Coeff.rat (100179) 2000000,Coeff.rat (19240581) 10000000]]
    ![![Coeff.rat (597461) 312500,Coeff.rat (710139) 400000,Coeff.rat (150413) 62500,Coeff.rat (3412483) 2500000,Coeff.rat (165327) 500000],![Coeff.rat (3182617) 2500000,Coeff.rat (1916373) 2000000,Coeff.rat (14141) 4000,Coeff.rat (1194679) 10000000,Coeff.rat (2147903) 10000000],![Coeff.rat (60914901) 10000000,Coeff.rat (31675077) 5000000,Coeff.rat (500623) 10000000,Coeff.rat (250221) 5000000,Coeff.rat (546643) 2500000],![Coeff.rat (37052077) 10000000,Coeff.rat (17679519) 5000000,Coeff.rat (28445797) 5000000,Coeff.rat (251073) 5000000,Coeff.rat (1766143) 10000000]]
  left := bySign
    ![![Coeff.rat (9385023) 5000000,Coeff.rat (19848519) 10000000,Coeff.rat (1727041) 1000000,Coeff.rat (4333757) 2500000,Coeff.rat (690719) 2500000],![Coeff.rat (32617477) 10000000,Coeff.rat (35963167) 10000000,Coeff.rat (28213013) 10000000,Coeff.rat (31394111) 10000000,Coeff.rat (1624497) 10000000],![Coeff.rat (48414383) 10000000,Coeff.rat (3792779) 1000000,Coeff.rat (131593) 2000000,Coeff.rat (60757) 500000,Coeff.rat (961719) 5000000],![Coeff.rat (3271263) 2500000,Coeff.rat (134957) 2000000,Coeff.rat (13511719) 5000000,Coeff.rat (7908389) 10000000,Coeff.rat (142559) 500000]]
    ![![Coeff.rat (903919) 500000,Coeff.rat (9143953) 5000000,Coeff.rat (5549991) 5000000,Coeff.rat (524631) 625000,Coeff.rat (20772777) 10000000],![Coeff.rat (6571069) 2000000,Coeff.rat (34003679) 10000000,Coeff.rat (10160367) 2500000,Coeff.rat (514259) 10000000,Coeff.rat (8973279) 5000000],![Coeff.rat (690407) 400000,Coeff.rat (14082181) 10000000,Coeff.rat (6365811) 5000000,Coeff.rat (554119) 10000000,Coeff.rat (12453789) 10000000],![Coeff.rat (5461891) 2000000,Coeff.rat (6038801) 625000,Coeff.rat (30460589) 10000000,Coeff.rat (502151) 10000000,Coeff.rat (17162731) 10000000]]
  B := bySign
    ![![0,Coeff.rat (731033) 5000000,Coeff.rat (967) 10000000,Coeff.rat (963) 10000000,Coeff.rat (2741) 2500000],![0,Coeff.rat (654003) 2500000,Coeff.rat (1147) 10000000,Coeff.rat (483) 5000000,Coeff.rat (2101) 2000000],![0,Coeff.rat (97) 2500000,Coeff.rat (653) 2500000,Coeff.rat (2527) 1250000,Coeff.rat (2529) 2500000],![0,Coeff.rat (1535731) 5000000,Coeff.rat (193) 5000000,Coeff.rat (22297) 10000000,Coeff.rat (53) 50000]]
    ![![0,Coeff.rat (995469) 10000000,Coeff.rat (259) 2500000,Coeff.rat (241) 2500000,Coeff.rat (5481) 5000000],![0,Coeff.rat (4200013) 5000000,Coeff.rat (2973) 10000000,Coeff.rat (15169) 5000000,Coeff.rat (12911) 10000000],![0,Coeff.rat (390889) 2500000,Coeff.rat (21) 625000,Coeff.rat (249) 10000000,Coeff.rat (1013) 1000000],![0,Coeff.rat (577059) 5000000,Coeff.rat (3) 31250,Coeff.rat (961) 10000000,Coeff.rat (333) 312500]]
  E := bySign
    ![![Coeff.rat (2579) 10000000,Coeff.rat (5249) 5000000,Coeff.rat (3641) 1000000,Coeff.rat (247) 1250000,Coeff.rat (218339) 5000000],![Coeff.rat (33521) 10000000,Coeff.rat (8121) 1250000,Coeff.rat (539) 10000000,Coeff.rat (273621) 1250000,Coeff.rat (1375733) 10000000],![Coeff.rat (156261) 10000000,Coeff.rat (1340911) 5000000,Coeff.rat (50859) 156250,Coeff.rat (118963) 156250,Coeff.rat (268411) 2000000],![Coeff.rat (631) 2500000,Coeff.rat (1183) 250000,Coeff.rat (2011) 625000,Coeff.rat (34491) 2500000,Coeff.rat (277099) 10000000]]
    ![![Coeff.rat (2509) 10000000,Coeff.rat (38913) 10000000,Coeff.rat (12613) 10000000,Coeff.rat (543) 2500000,Coeff.rat (162147) 10000000],![Coeff.rat (3579) 10000000,Coeff.rat (25831) 2000000,Coeff.rat (10353) 2500000,Coeff.rat (295481) 10000000,Coeff.rat (28271) 2000000],![Coeff.rat (112161) 10000000,Coeff.rat (50499) 5000000,Coeff.rat (103957) 1250000,Coeff.rat (2032207) 2000000,Coeff.rat (220337) 2000000],![Coeff.rat (2527) 10000000,Coeff.rat (313) 10000000,Coeff.rat (1188493) 10000000,Coeff.rat (3) 62500,Coeff.rat (1894853) 10000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (37213) 10000000,Coeff.rat (201) 1000000],![Coeff.rat (547) 2500000,Coeff.rat (3977) 2500000],![Coeff.rat (20999) 10000000,Coeff.rat (10707) 2500000],![Coeff.rat (8763153) 5000000,Coeff.rat (799) 5000000]]
    ![![Coeff.rat (29117) 2000000,Coeff.rat (1037) 5000000],![Coeff.rat (2993) 5000000,Coeff.rat (56201) 10000000],![Coeff.rat (5476809) 1250000,Coeff.rat (12009) 1000000],![Coeff.rat (1827) 5000000,Coeff.rat (1669) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (51298351) 10000000,Coeff.rat (59) 312500],![Coeff.rat (5591101) 10000000,Coeff.rat (6461609) 5000000],![Coeff.rat (377) 200000,Coeff.rat (40823) 10000000],![Coeff.rat (14006477) 2000000,Coeff.rat (6431997) 2500000]]
    ![![Coeff.rat (41654299) 10000000,Coeff.rat (11948937) 10000000],![Coeff.rat (17350951) 10000000,Coeff.rat (26953) 5000000],![Coeff.rat (106961) 10000000,Coeff.rat (64693) 5000000],![Coeff.rat (53820733) 10000000,Coeff.rat (707) 2500000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (1961391) 250000
  delta := Coeff.rat (15071429) 2500000
  scale := Coeff.rat (1307403) 1250000

def model12_3 := packModel frame12_3 schur12_3 curve12_3 bounds12

theorem squares12_3 : model12_3.Squares :=
  pack_squares good12_3 frame12_3_axes

def models12 : Fin 4 → Model := ![model12_0,model12_1,model12_2,model12_3]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.squares12_0
#print axioms KuramotoCore.Round12.SmallArc.squares12_1
#print axioms KuramotoCore.Round12.SmallArc.squares12_2
#print axioms KuramotoCore.Round12.SmallArc.squares12_3
