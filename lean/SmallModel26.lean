import SmallModelPack
import SmallSchur26

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open SmallSign

def bounds26 : Bounds where
  x0 := ![Coeff.rat (122270071792969) 125000000000000,Coeff.rat (268020445675001) 500000000000000,Coeff.rat (-458867133299999) 500000000000000,Coeff.rat (-176744488812499) 500000000000000]
  x1 := ![Coeff.rat (250677007468751) 500000000000000,Coeff.rat (124363503354167) 125000000000000,Coeff.rat (-226129550718749) 500000000000000,Coeff.rat (-433127703187499) 500000000000000]
  y1 := ![Coeff.rat (10000000047581) 20000000000000,Coeff.rat (42897360207533) 500000000000000,Coeff.rat (-499999995241903) 1000000000000000,Coeff.rat (1) 500000000000000]
  y3 := ![Coeff.rat (10000000047581) 20000000000000,Coeff.rat (1) 500000000000000,Coeff.rat (-499999995241903) 1000000000000000,Coeff.rat (42897360207533) 500000000000000]
  i1 := Coeff.rat (108964003676661) 100000000000000
  i3 := Coeff.rat (108964003676661) 100000000000000

def frame26_0 : Frame := ⟨Coeff.rat (8561807) 10000000,Coeff.rat (11438193) 10000000,![Coeff.rat (-66955) 8561807,Coeff.rat (-13151456) 8561807,Coeff.rat (429809) 8561807,Coeff.rat (13081565) 8561807],![Coeff.rat (14992988) 11438193,Coeff.rat (-3375335) 11438193,Coeff.rat (-4055725) 3812731,Coeff.rat (-1117388) 3812731]⟩

theorem frame26_0_axes : frame26_0.axes=axes26_0 := by
  norm_num [frame26_0,Frame.axes,axes26_0]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve26_0 : Curve where
  right := bySign
    ![![Coeff.rat (18383839) 10000000,Coeff.rat (7478171) 5000000,Coeff.rat (7166111) 5000000,Coeff.rat (431779) 5000000,Coeff.rat (22347863) 10000000],![Coeff.rat (16329421) 10000000,Coeff.rat (4099551) 2500000,Coeff.rat (39158691) 10000000,Coeff.rat (11999851) 1000000,Coeff.rat (10448753) 2000000],![Coeff.rat (9844669) 2000000,Coeff.rat (36144001) 10000000,Coeff.rat (241173) 2000000,Coeff.rat (1219891) 10000000,Coeff.rat (961841) 1250000],![Coeff.rat (1715467) 500000,Coeff.rat (477253) 156250,Coeff.rat (17690913) 2500000,Coeff.rat (125313) 2500000,Coeff.rat (1330979) 1250000]]
    ![![Coeff.rat (3808413) 2000000,Coeff.rat (10016539) 5000000,Coeff.rat (714333) 250000,Coeff.rat (126983) 1000000,Coeff.rat (1631301) 10000000],![Coeff.rat (7907071) 10000000,Coeff.rat (142959) 500000,Coeff.rat (4888913) 2500000,Coeff.rat (487877) 1250000,Coeff.rat (1480693) 5000000],![Coeff.rat (11906413) 1000000,Coeff.rat (119350011) 10000000,Coeff.rat (41156069) 5000000,Coeff.rat (492587) 5000000,Coeff.rat (1383099) 5000000],![Coeff.rat (32070423) 10000000,Coeff.rat (15756627) 5000000,Coeff.rat (17614033) 10000000,Coeff.rat (19751293) 5000000,Coeff.rat (1090031) 5000000]]
  left := bySign
    ![![Coeff.rat (9512061) 5000000,Coeff.rat (492801) 250000,Coeff.rat (5711981) 2000000,Coeff.rat (47253) 312500,Coeff.rat (1781587) 10000000],![Coeff.rat (32714881) 10000000,Coeff.rat (14985873) 5000000,Coeff.rat (21867793) 10000000,Coeff.rat (18912787) 5000000,Coeff.rat (250707) 5000000],![Coeff.rat (23592077) 2000000,Coeff.rat (29938893) 2500000,Coeff.rat (968443) 5000000,Coeff.rat (1951859) 5000000,Coeff.rat (273633) 1250000],![Coeff.rat (3786241) 5000000,Coeff.rat (1535557) 2500000,Coeff.rat (10256133) 10000000,Coeff.rat (2942453) 2500000,Coeff.rat (2791489) 10000000]]
    ![![Coeff.rat (17952119) 10000000,Coeff.rat (17226877) 10000000,Coeff.rat (2092291) 2000000,Coeff.rat (250497) 5000000,Coeff.rat (11469417) 5000000],![Coeff.rat (8418639) 2500000,Coeff.rat (44454779) 10000000,Coeff.rat (29891427) 10000000,Coeff.rat (586647) 10000000,Coeff.rat (5171729) 5000000],![Coeff.rat (49561387) 10000000,Coeff.rat (31110031) 10000000,Coeff.rat (501067) 10000000,Coeff.rat (13102631) 10000000,Coeff.rat (2705759) 5000000],![Coeff.rat (298907) 156250,Coeff.rat (787911) 2000000,Coeff.rat (97941073) 10000000,Coeff.rat (6540147) 5000000,Coeff.rat (3283979) 5000000]]
  B := bySign
    ![![0,Coeff.rat (14691) 2500000,Coeff.rat (1) 80000,Coeff.rat (3311) 2500000,Coeff.rat (10097) 10000000],![0,Coeff.rat (4473) 5000000,Coeff.rat (563) 10000000,Coeff.rat (609) 10000000,Coeff.rat (1357) 1250000],![0,Coeff.rat (51) 5000000,Coeff.rat (589) 156250,Coeff.rat (86659) 10000000,Coeff.rat (5039) 5000000],![0,Coeff.rat (69) 625000,Coeff.rat (601) 10000000,Coeff.rat (6517) 5000000,Coeff.rat (10171) 10000000]]
    ![![0,Coeff.rat (1337) 2500000,Coeff.rat (61) 500000,Coeff.rat (5941) 2500000,Coeff.rat (511) 500000],![0,Coeff.rat (6279) 10000000,Coeff.rat (24143) 10000000,Coeff.rat (119079) 5000000,Coeff.rat (1) 1000],![0,Coeff.rat (239) 5000000,Coeff.rat (3) 62500,Coeff.rat (2061) 1000000,Coeff.rat (10269) 10000000],![0,Coeff.rat (3359) 1000000,Coeff.rat (97) 5000000,Coeff.rat (33) 1250000,Coeff.rat (5103) 5000000]]
  E := bySign
    ![![Coeff.rat (106773) 5000000,Coeff.rat (44151) 2000000,Coeff.rat (15067) 625000,Coeff.rat (341609) 10000000,Coeff.rat (346779) 5000000],![Coeff.rat (206051) 10000000,Coeff.rat (350839) 10000000,Coeff.rat (34159) 10000000,Coeff.rat (341) 400000,Coeff.rat (6653961) 10000000],![Coeff.rat (4057) 10000000,Coeff.rat (296471) 10000000,Coeff.rat (372367) 2000000,Coeff.rat (436953) 2500000,Coeff.rat (1434881) 5000000],![Coeff.rat (103113) 5000000,Coeff.rat (157073) 10000000,Coeff.rat (21223) 625000,Coeff.rat (169639) 5000000,Coeff.rat (1083571) 10000000]]
    ![![Coeff.rat (57659) 2500000,Coeff.rat (233281) 10000000,Coeff.rat (33351) 1250000,Coeff.rat (77347) 10000000,Coeff.rat (1046649) 10000000],![Coeff.rat (13421) 625000,Coeff.rat (170737) 10000000,Coeff.rat (444197) 10000000,Coeff.rat (249859) 1000000,Coeff.rat (539339) 10000000],![Coeff.rat (7609) 10000000,Coeff.rat (171919) 10000000,Coeff.rat (6801) 250000,Coeff.rat (81399) 625000,Coeff.rat (1054843) 5000000],![Coeff.rat (19743) 1000000,Coeff.rat (294109) 10000000,Coeff.rat (4191) 1000000,Coeff.rat (471413) 10000000,Coeff.rat (9733) 250000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (51483989) 10000000,Coeff.rat (86711977) 10000000],![Coeff.rat (987257) 10000000,Coeff.rat (2113) 10000000],![Coeff.rat (1) 10000000,Coeff.rat (7) 5000000],![Coeff.rat (20669833) 10000000,Coeff.rat (547351) 625000]]
    ![![Coeff.rat (62594499) 10000000,Coeff.rat (83567959) 10000000],![Coeff.rat (9032413) 10000000,Coeff.rat (1) 10000000],![Coeff.rat (997) 10000000,Coeff.rat (1061) 10000000],![Coeff.rat (592581) 400000,Coeff.rat (7) 625000]]
  eta1 := bySign
    ![![Coeff.rat (7) 10000000,Coeff.rat (1) 312500],![Coeff.rat (321) 5000000,Coeff.rat (1273) 10000000],![Coeff.rat (1) 10000000,Coeff.rat (3) 2500000],![Coeff.rat (541) 5000000,Coeff.rat (449) 5000000]]
    ![![Coeff.rat (661) 10000000,Coeff.rat (1049) 10000000],![Coeff.rat (11) 1000000,Coeff.rat (1) 10000000],![Coeff.rat (249) 2500000,Coeff.rat (981) 10000000],![Coeff.rat (1) 1250000,Coeff.rat (7) 625000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (109324771) 5000000
  delta := Coeff.rat (23478827) 5000000
  scale := Coeff.rat (17750829) 10000000

def model26_0 := packModel frame26_0 schur26_0 curve26_0 bounds26

theorem squares26_0 : model26_0.Squares :=
  pack_squares good26_0 frame26_0_axes

def frame26_1 : Frame := ⟨Coeff.rat (10232097) 10000000,Coeff.rat (9767903) 10000000,![Coeff.rat (2165560) 10232097,Coeff.rat (-14884640) 10232097,Coeff.rat (852524) 10232097,Coeff.rat (13399694) 10232097],![Coeff.rat (13649055) 9767903,Coeff.rat (-2674260) 9767903,Coeff.rat (-9899994) 9767903,Coeff.rat (-3854300) 9767903]⟩

theorem frame26_1_axes : frame26_1.axes=axes26_1 := by
  norm_num [frame26_1,Frame.axes,axes26_1]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve26_1 : Curve where
  right := bySign
    ![![Coeff.rat (17859853) 10000000,Coeff.rat (16408989) 10000000,Coeff.rat (3808453) 2000000,Coeff.rat (56073) 1000000,Coeff.rat (3747809) 2000000],![Coeff.rat (19919171) 10000000,Coeff.rat (3559983) 10000000,Coeff.rat (277081) 2000000,Coeff.rat (119999223) 10000000,Coeff.rat (47052183) 10000000],![Coeff.rat (36131653) 10000000,Coeff.rat (45243) 12500,Coeff.rat (138677) 2500000,Coeff.rat (8181) 156250,Coeff.rat (6445973) 10000000],![Coeff.rat (1129419) 250000,Coeff.rat (1045787) 200000,Coeff.rat (27251417) 5000000,Coeff.rat (1097203) 10000000,Coeff.rat (39672801) 10000000]]
    ![![Coeff.rat (1146643) 625000,Coeff.rat (17618309) 10000000,Coeff.rat (2279407) 1000000,Coeff.rat (6825543) 10000000,Coeff.rat (6887) 62500],![Coeff.rat (1634071) 1000000,Coeff.rat (4158759) 5000000,Coeff.rat (22731789) 5000000,Coeff.rat (101079) 1000000,Coeff.rat (1123767) 5000000],![Coeff.rat (3252201) 500000,Coeff.rat (24093293) 10000000,Coeff.rat (97770471) 10000000,Coeff.rat (11038703) 5000000,Coeff.rat (3065729) 10000000],![Coeff.rat (43234469) 10000000,Coeff.rat (41187001) 10000000,Coeff.rat (3086863) 1250000,Coeff.rat (501923) 10000000,Coeff.rat (724119) 2000000]]
  left := bySign
    ![![Coeff.rat (1867667) 1250000,Coeff.rat (7717201) 5000000,Coeff.rat (11476811) 5000000,Coeff.rat (479183) 5000000,Coeff.rat (405373) 2500000],![Coeff.rat (15377513) 5000000,Coeff.rat (16252347) 5000000,Coeff.rat (19845149) 10000000,Coeff.rat (9468423) 5000000,Coeff.rat (355673) 156250],![Coeff.rat (12508807) 2500000,Coeff.rat (21209873) 5000000,Coeff.rat (817263) 10000000,Coeff.rat (61133) 400000,Coeff.rat (366941) 1000000],![Coeff.rat (1938349) 1250000,Coeff.rat (19442049) 10000000,Coeff.rat (14381) 80000,Coeff.rat (26224583) 5000000,Coeff.rat (144381) 500000]]
    ![![Coeff.rat (3571619) 2500000,Coeff.rat (615669) 500000,Coeff.rat (10858553) 10000000,Coeff.rat (513199) 10000000,Coeff.rat (1640657) 1000000],![Coeff.rat (7891151) 2500000,Coeff.rat (36597581) 10000000,Coeff.rat (1901053) 2000000,Coeff.rat (511199) 10000000,Coeff.rat (3577701) 2000000],![Coeff.rat (42036529) 10000000,Coeff.rat (10562503) 1250000,Coeff.rat (942821) 10000000,Coeff.rat (238709) 1250000,Coeff.rat (3544301) 5000000],![Coeff.rat (21778529) 10000000,Coeff.rat (3295801) 1000000,Coeff.rat (303333) 5000000,Coeff.rat (527127) 10000000,Coeff.rat (11406131) 10000000]]
  B := bySign
    ![![0,Coeff.rat (18699) 1250000,Coeff.rat (383) 5000000,Coeff.rat (4617) 2500000,Coeff.rat (10227) 10000000],![0,Coeff.rat (32871) 2000000,Coeff.rat (31) 625000,Coeff.rat (173) 2500000,Coeff.rat (2199) 2000000],![0,Coeff.rat (121) 2500000,Coeff.rat (3407) 5000000,Coeff.rat (13843) 5000000,Coeff.rat (5229) 5000000],![0,Coeff.rat (1269) 625000,Coeff.rat (73) 2500000,Coeff.rat (229) 10000000,Coeff.rat (1027) 1000000]]
    ![![0,Coeff.rat (78489) 2500000,Coeff.rat (193) 5000000,Coeff.rat (91) 1250000,Coeff.rat (5261) 1250000],![0,Coeff.rat (6673) 1000000,Coeff.rat (177) 2500000,Coeff.rat (5549) 2500000,Coeff.rat (10239) 10000000],![0,Coeff.rat (67) 2000000,Coeff.rat (59) 2000000,Coeff.rat (9) 312500,Coeff.rat (1263) 1250000],![0,Coeff.rat (2257) 500000,Coeff.rat (89) 312500,Coeff.rat (1077) 10000000,Coeff.rat (11027) 10000000]]
  E := bySign
    ![![Coeff.rat (106741) 5000000,Coeff.rat (56417) 2500000,Coeff.rat (238911) 10000000,Coeff.rat (17097) 625000,Coeff.rat (65951) 2000000],![Coeff.rat (212839) 10000000,Coeff.rat (168561) 5000000,Coeff.rat (508127) 10000000,Coeff.rat (67507) 5000000,Coeff.rat (809503) 5000000],![Coeff.rat (659) 400000,Coeff.rat (13237) 5000000,Coeff.rat (1933093) 2000000,Coeff.rat (1464573) 5000000,Coeff.rat (2167) 400000],![Coeff.rat (43831) 1000000,Coeff.rat (583861) 10000000,Coeff.rat (54179) 5000000,Coeff.rat (492031) 2500000,Coeff.rat (242841) 2500000]]
    ![![Coeff.rat (2643) 125000,Coeff.rat (121667) 5000000,Coeff.rat (14417) 500000,Coeff.rat (57249) 2500000,Coeff.rat (518549) 10000000],![Coeff.rat (219607) 10000000,Coeff.rat (12971) 5000000,Coeff.rat (4757729) 10000000,Coeff.rat (12713) 5000000,Coeff.rat (370159) 5000000],![Coeff.rat (2557) 10000000,Coeff.rat (4153) 400000,Coeff.rat (4507) 1250000,Coeff.rat (29501) 2500000,Coeff.rat (608227) 5000000],![Coeff.rat (441061) 10000000,Coeff.rat (67291) 10000000,Coeff.rat (3989423) 10000000,Coeff.rat (176237) 2500000,Coeff.rat (65307) 1250000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (621) 10000000,Coeff.rat (2257) 5000000],![Coeff.rat (5709) 10000000,Coeff.rat (11201) 10000000],![Coeff.rat (107) 1000000,Coeff.rat (449) 5000000],![Coeff.rat (5746709) 2000000,Coeff.rat (1239867) 625000]]
    ![![Coeff.rat (683) 10000000,Coeff.rat (74001831) 10000000],![Coeff.rat (11) 16000,Coeff.rat (1693) 2500000],![Coeff.rat (49) 1250000,Coeff.rat (239) 5000000],![Coeff.rat (40261) 10000000,Coeff.rat (641) 2500000]]
  eta1 := bySign
    ![![Coeff.rat (777) 10000000,Coeff.rat (237) 2500000],![Coeff.rat (229) 2500000,Coeff.rat (661) 1000000],![Coeff.rat (1071) 10000000,Coeff.rat (897) 10000000],![Coeff.rat (373) 10000000,Coeff.rat (421) 10000000]]
    ![![Coeff.rat (277) 5000000,Coeff.rat (413) 5000000],![Coeff.rat (5277) 10000000,Coeff.rat (4497) 10000000],![Coeff.rat (393) 10000000,Coeff.rat (3) 62500],![Coeff.rat (151) 10000000,Coeff.rat (133) 1250000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (275116687) 10000000
  delta := Coeff.rat (441107) 10000000
  scale := Coeff.rat (17344407) 10000000

def model26_1 := packModel frame26_1 schur26_1 curve26_1 bounds26

theorem squares26_1 : model26_1.Squares :=
  pack_squares good26_1 frame26_1_axes

def frame26_2 : Frame := ⟨Coeff.rat (8946137) 10000000,Coeff.rat (11053863) 10000000,![Coeff.rat (105962) 8946137,Coeff.rat (-13351913) 8946137,Coeff.rat (738054) 8946137,Coeff.rat (13433170) 8946137],![Coeff.rat (14704571) 11053863,Coeff.rat (-3086626) 11053863,Coeff.rat (-12556420) 11053863,Coeff.rat (-3232909) 11053863]⟩

theorem frame26_2_axes : frame26_2.axes=axes26_2 := by
  norm_num [frame26_2,Frame.axes,axes26_2]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve26_2 : Curve where
  right := bySign
    ![![Coeff.rat (20785647) 10000000,Coeff.rat (17130639) 10000000,Coeff.rat (14850693) 10000000,Coeff.rat (1930267) 2000000,Coeff.rat (3911503) 2000000],![Coeff.rat (1926607) 1250000,Coeff.rat (8895817) 10000000,Coeff.rat (5314733) 1000000,Coeff.rat (7499953) 625000,Coeff.rat (50517763) 10000000],![Coeff.rat (56969659) 10000000,Coeff.rat (27902691) 10000000,Coeff.rat (62503) 1250000,Coeff.rat (20740753) 10000000,Coeff.rat (254669) 1250000],![Coeff.rat (30236021) 10000000,Coeff.rat (7371161) 2500000,Coeff.rat (113597) 20000,Coeff.rat (415707) 2000000,Coeff.rat (1962587) 1000000]]
    ![![Coeff.rat (10953017) 5000000,Coeff.rat (22293481) 10000000,Coeff.rat (16887879) 5000000,Coeff.rat (1251) 25000,Coeff.rat (2347939) 2500000],![Coeff.rat (6725001) 10000000,Coeff.rat (905483) 1250000,Coeff.rat (799423) 1250000,Coeff.rat (12286661) 10000000,Coeff.rat (387879) 1250000],![Coeff.rat (11921727) 1000000,Coeff.rat (118980027) 10000000,Coeff.rat (22640083) 2000000,Coeff.rat (345787) 5000000,Coeff.rat (709959) 2500000],![Coeff.rat (28468057) 10000000,Coeff.rat (7579669) 2500000,Coeff.rat (1167919) 1250000,Coeff.rat (19414423) 2500000,Coeff.rat (1229033) 10000000]]
  left := bySign
    ![![Coeff.rat (2756577) 1250000,Coeff.rat (3191323) 1250000,Coeff.rat (23736051) 10000000,Coeff.rat (3673157) 2000000,Coeff.rat (1784717) 10000000],![Coeff.rat (1851249) 625000,Coeff.rat (23235763) 10000000,Coeff.rat (32949267) 10000000,Coeff.rat (6319039) 2000000,Coeff.rat (3129) 62500],![Coeff.rat (23822407) 2000000,Coeff.rat (119089269) 10000000,Coeff.rat (14636097) 1250000,Coeff.rat (654579) 10000000,Coeff.rat (1961977) 10000000],![Coeff.rat (9154653) 10000000,Coeff.rat (1379559) 2000000,Coeff.rat (824579) 2000000,Coeff.rat (15007197) 5000000,Coeff.rat (1426533) 5000000]]
    ![![Coeff.rat (20941101) 10000000,Coeff.rat (9306461) 5000000,Coeff.rat (182161) 125000,Coeff.rat (268623) 5000000,Coeff.rat (40340481) 10000000],![Coeff.rat (30786977) 10000000,Coeff.rat (29509287) 10000000,Coeff.rat (29441141) 5000000,Coeff.rat (62633) 1250000,Coeff.rat (4112731) 2500000],![Coeff.rat (55673773) 10000000,Coeff.rat (34019707) 10000000,Coeff.rat (250423) 5000000,Coeff.rat (13176963) 10000000,Coeff.rat (568111) 10000000],![Coeff.rat (238793) 125000,Coeff.rat (1343887) 10000000,Coeff.rat (44049469) 5000000,Coeff.rat (96233011) 10000000,Coeff.rat (12895827) 10000000]]
  B := bySign
    ![![0,Coeff.rat (5781) 2500000,Coeff.rat (1747) 10000000,Coeff.rat (239) 2000000,Coeff.rat (2061) 2000000],![0,Coeff.rat (51) 2500000,Coeff.rat (41) 2000000,Coeff.rat (53) 2000000,Coeff.rat (1301) 1250000],![0,Coeff.rat (7) 5000000,Coeff.rat (1) 500000,Coeff.rat (23) 1000000,Coeff.rat (5347) 5000000],![0,Coeff.rat (48381) 10000000,Coeff.rat (6297) 10000000,Coeff.rat (17) 625000,Coeff.rat (10137) 10000000]]
    ![![0,Coeff.rat (267) 10000000,Coeff.rat (201) 10000000,Coeff.rat (133) 5000000,Coeff.rat (131) 125000],![0,Coeff.rat (833) 10000000,Coeff.rat (437) 10000000,Coeff.rat (89) 1250000,Coeff.rat (2001) 2000000],![0,Coeff.rat (373) 10000000,Coeff.rat (13) 312500,Coeff.rat (1991) 10000000,Coeff.rat (119999) 10000000],![0,Coeff.rat (32401) 10000000,Coeff.rat (643) 10000000,Coeff.rat (431) 10000000,Coeff.rat (2579) 2500000]]
  E := bySign
    ![![Coeff.rat (2519) 10000000,Coeff.rat (1157) 400000,Coeff.rat (19873) 10000000,Coeff.rat (31441) 5000000,Coeff.rat (896833) 10000000],![Coeff.rat (2711) 625000,Coeff.rat (21983) 5000000,Coeff.rat (69) 10000000,Coeff.rat (97) 10000000,Coeff.rat (19863) 78125],![Coeff.rat (13639) 1000000,Coeff.rat (131501) 5000000,Coeff.rat (18581) 10000000,Coeff.rat (2657) 1250000,Coeff.rat (754661) 2500000],![Coeff.rat (21187) 5000000,Coeff.rat (2779) 2000000,Coeff.rat (8589) 2000000,Coeff.rat (551) 2000000,Coeff.rat (36461) 400000]]
    ![![Coeff.rat (3429) 10000000,Coeff.rat (4017) 2000000,Coeff.rat (19) 1250000,Coeff.rat (481) 5000000,Coeff.rat (691121) 2500000],![Coeff.rat (10059) 2500000,Coeff.rat (31541) 5000000,Coeff.rat (143) 10000000,Coeff.rat (36911) 2000000,Coeff.rat (571687) 10000000],![Coeff.rat (42593) 2500000,Coeff.rat (237217) 5000000,Coeff.rat (334911) 10000000,Coeff.rat (239837) 10000000,Coeff.rat (2454607) 10000000],![Coeff.rat (43181) 10000000,Coeff.rat (75527) 10000000,Coeff.rat (937) 312500,Coeff.rat (53) 1250000,Coeff.rat (948301) 5000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (1740237) 1250000,Coeff.rat (703113) 78125],![Coeff.rat (3058537) 2000000,Coeff.rat (3181) 5000000],![Coeff.rat (3) 5000000,Coeff.rat (7) 5000000],![Coeff.rat (6267073) 2000000,Coeff.rat (294747) 400000]]
    ![![Coeff.rat (10254379) 10000000,Coeff.rat (17999693) 2000000],![Coeff.rat (1181221) 1250000,Coeff.rat (223) 62500],![Coeff.rat (1) 16000,Coeff.rat (411) 5000000],![Coeff.rat (25779887) 10000000,Coeff.rat (1253) 2000000]]
  eta1 := bySign
    ![![Coeff.rat (97) 2500000,Coeff.rat (111) 2000000],![Coeff.rat (13) 625000,Coeff.rat (57) 1250000],![Coeff.rat (3) 5000000,Coeff.rat (7) 5000000],![Coeff.rat (81) 2000000,Coeff.rat (571) 10000000]]
    ![![Coeff.rat (21) 1250000,Coeff.rat (17) 500000],![Coeff.rat (11) 200000,Coeff.rat (263) 10000000],![Coeff.rat (571) 10000000,Coeff.rat (787) 10000000],![Coeff.rat (87) 10000000,Coeff.rat (67) 625000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (38544557) 5000000
  delta := Coeff.rat (45741499) 10000000
  scale := Coeff.rat (17215337) 10000000

def model26_2 := packModel frame26_2 schur26_2 curve26_2 bounds26

theorem squares26_2 : model26_2.Squares :=
  pack_squares good26_2 frame26_2_axes

def frame26_3 : Frame := ⟨Coeff.rat (1197219) 1250000,Coeff.rat (1302781) 1250000,![Coeff.rat (-14566) 399073,Coeff.rat (-14530183) 9577752,Coeff.rat (258599) 9577752,Coeff.rat (1838273) 1197219],![Coeff.rat (13047341) 10422248,Coeff.rat (-1277097) 10422248,Coeff.rat (-8679051) 5211124,Coeff.rat (-1839899) 10422248]⟩

theorem frame26_3_axes : frame26_3.axes=axes26_3 := by
  norm_num [frame26_3,Frame.axes,axes26_3]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve26_3 : Curve where
  right := bySign
    ![![Coeff.rat (14181599) 5000000,Coeff.rat (421359) 1000000,Coeff.rat (17631033) 10000000,Coeff.rat (741) 12500,Coeff.rat (20621361) 5000000],![Coeff.rat (12781703) 2500000,Coeff.rat (105481) 31250,Coeff.rat (49507309) 5000000,Coeff.rat (23986541) 2000000,Coeff.rat (6868057) 1250000],![Coeff.rat (4883437) 2500000,Coeff.rat (3557607) 2500000,Coeff.rat (2743261) 2000000,Coeff.rat (36743) 625000,Coeff.rat (1833163) 2500000],![Coeff.rat (469723) 250000,Coeff.rat (3032311) 2000000,Coeff.rat (1243723) 125000,Coeff.rat (919579) 10000000,Coeff.rat (13895351) 5000000]]
    ![![Coeff.rat (3417861) 1250000,Coeff.rat (24268083) 10000000,Coeff.rat (3598529) 1000000,Coeff.rat (37817) 400000,Coeff.rat (97443) 625000],![Coeff.rat (49695099) 10000000,Coeff.rat (1755159) 10000000,Coeff.rat (7835861) 1250000,Coeff.rat (1118611) 10000000,Coeff.rat (3613569) 10000000],![Coeff.rat (20289569) 10000000,Coeff.rat (23506001) 10000000,Coeff.rat (85479117) 10000000,Coeff.rat (763061) 10000000,Coeff.rat (641329) 2500000],![Coeff.rat (16084847) 10000000,Coeff.rat (8116401) 10000000,Coeff.rat (3867173) 2000000,Coeff.rat (34809831) 10000000,Coeff.rat (1776609) 10000000]]
  left := bySign
    ![![Coeff.rat (12415867) 2500000,Coeff.rat (26014967) 5000000,Coeff.rat (16480799) 10000000,Coeff.rat (1526669) 10000000,Coeff.rat (16213) 100000],![Coeff.rat (26070797) 10000000,Coeff.rat (22375649) 5000000,Coeff.rat (340911) 5000000,Coeff.rat (10336931) 10000000,Coeff.rat (66339) 1250000],![Coeff.rat (5462409) 2500000,Coeff.rat (51405287) 10000000,Coeff.rat (53026639) 10000000,Coeff.rat (823039) 2000000,Coeff.rat (4219467) 10000000],![Coeff.rat (7312831) 1250000,Coeff.rat (6979959) 2500000,Coeff.rat (5455189) 2000000,Coeff.rat (537099) 156250,Coeff.rat (3776267) 10000000]]
    ![![Coeff.rat (35993149) 10000000,Coeff.rat (21655791) 10000000,Coeff.rat (1328067) 10000000,Coeff.rat (896523) 10000000,Coeff.rat (42656539) 10000000],![Coeff.rat (1257591) 500000,Coeff.rat (83330277) 10000000,Coeff.rat (500221) 10000000,Coeff.rat (25899) 500000,Coeff.rat (2574939) 2000000],![Coeff.rat (10619229) 5000000,Coeff.rat (3112863) 1250000,Coeff.rat (7135933) 10000000,Coeff.rat (3290657) 5000000,Coeff.rat (610627) 400000],![Coeff.rat (1511061) 250000,Coeff.rat (4677569) 625000,Coeff.rat (59808271) 5000000,Coeff.rat (119916993) 10000000,Coeff.rat (6446983) 5000000]]
  B := bySign
    ![![0,Coeff.rat (13589) 5000000,Coeff.rat (5027) 5000000,Coeff.rat (12969) 5000000,Coeff.rat (3927) 1000000],![0,Coeff.rat (1469) 1250000,Coeff.rat (1409) 5000000,Coeff.rat (81) 1250000,Coeff.rat (2173) 2000000],![0,Coeff.rat (11) 10000000,Coeff.rat (21) 10000000,Coeff.rat (53123) 5000000,Coeff.rat (2019) 2000000],![0,Coeff.rat (7793) 5000000,Coeff.rat (329) 10000000,Coeff.rat (61) 2500000,Coeff.rat (10279) 10000000]]
    ![![0,Coeff.rat (4339) 2500000,Coeff.rat (4769) 5000000,Coeff.rat (12569) 10000000,Coeff.rat (27497) 5000000],![0,Coeff.rat (49349) 10000000,Coeff.rat (99) 2000000,Coeff.rat (10397) 5000000,Coeff.rat (1) 1000],![0,Coeff.rat (189) 5000000,Coeff.rat (93) 2500000,Coeff.rat (19) 500000,Coeff.rat (10237) 10000000],![0,Coeff.rat (11) 10000000,Coeff.rat (21) 10000000,Coeff.rat (169) 10000000,Coeff.rat (1977) 250000]]
  E := bySign
    ![![Coeff.rat (13) 500,Coeff.rat (82789) 2000000,Coeff.rat (85163) 10000000,Coeff.rat (162559) 2000000,Coeff.rat (143157) 2000000],![Coeff.rat (44487) 1000000,Coeff.rat (30521) 2000000,Coeff.rat (45411) 10000000,Coeff.rat (3138373) 10000000,Coeff.rat (3577381) 2000000],![Coeff.rat (1) 4000,Coeff.rat (65929) 5000000,Coeff.rat (164889) 5000000,Coeff.rat (206113) 2500000,Coeff.rat (566579) 5000000],![Coeff.rat (356261) 10000000,Coeff.rat (233929) 5000000,Coeff.rat (573) 625000,Coeff.rat (119779) 1000000,Coeff.rat (9594) 78125]]
    ![![Coeff.rat (268037) 10000000,Coeff.rat (24597) 400000,Coeff.rat (100591) 5000000,Coeff.rat (142673) 2000000,Coeff.rat (2557) 40000],![Coeff.rat (342951) 10000000,Coeff.rat (159097) 2000000,Coeff.rat (632609) 10000000,Coeff.rat (2466007) 5000000,Coeff.rat (156069) 1250000],![Coeff.rat (531) 1000000,Coeff.rat (18221) 2000000,Coeff.rat (167639) 10000000,Coeff.rat (439779) 5000000,Coeff.rat (3031949) 10000000],![Coeff.rat (280309) 10000000,Coeff.rat (9059) 250000,Coeff.rat (26377) 5000000,Coeff.rat (783979) 10000000,Coeff.rat (308429) 5000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (7) 2500000,Coeff.rat (25044399) 5000000],![Coeff.rat (61) 1250000,Coeff.rat (821) 10000000],![Coeff.rat (3) 10000000,Coeff.rat (17) 10000000],![Coeff.rat (37) 625000,Coeff.rat (689) 10000000]]
    ![![Coeff.rat (9368507) 10000000,Coeff.rat (52018301) 10000000],![Coeff.rat (7) 10000000,Coeff.rat (1) 5000000],![Coeff.rat (1069) 10000000,Coeff.rat (1143) 10000000],![Coeff.rat (3) 10000000,Coeff.rat (9) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (17) 10000000,Coeff.rat (5417) 10000000],![Coeff.rat (489) 10000000,Coeff.rat (821) 10000000],![Coeff.rat (1) 5000000,Coeff.rat (3) 2500000],![Coeff.rat (29) 500000,Coeff.rat (171) 2500000]]
    ![![Coeff.rat (859) 10000000,Coeff.rat (2663) 10000000],![Coeff.rat (7) 10000000,Coeff.rat (1) 10000000],![Coeff.rat (933) 10000000,Coeff.rat (291) 2500000],![Coeff.rat (1) 5000000,Coeff.rat (9) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (148770609) 5000000
  delta := Coeff.rat (3483591) 1250000
  scale := Coeff.rat (7689427) 10000000

def model26_3 := packModel frame26_3 schur26_3 curve26_3 bounds26

theorem squares26_3 : model26_3.Squares :=
  pack_squares good26_3 frame26_3_axes

def models26 : Fin 4 → Model := ![model26_0,model26_1,model26_2,model26_3]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.squares26_0
#print axioms KuramotoCore.Round12.SmallArc.squares26_1
#print axioms KuramotoCore.Round12.SmallArc.squares26_2
#print axioms KuramotoCore.Round12.SmallArc.squares26_3
