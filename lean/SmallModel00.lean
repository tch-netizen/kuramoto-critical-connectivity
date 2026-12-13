import SmallModelPack
import SmallSchur00

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open SmallSign

def bounds00 : Bounds where
  x0 := ![Coeff.rat (600660573750001) 500000000000000,Coeff.rat (250000000000001) 500000000000000,Coeff.rat (-454660572499999) 500000000000000,Coeff.rat (-162642289999999) 500000000000000]
  x1 := ![Coeff.rat (300330286875001) 500000000000000,Coeff.rat (478160573750001) 500000000000000,Coeff.rat (-180330285624999) 500000000000000,Coeff.rat (-355660572499999) 500000000000000]
  y1 := ![Coeff.rat (100000000261419) 200000000000000,Coeff.rat (43678857500001) 500000000000000,Coeff.rat (-499999997385813) 1000000000000000,Coeff.rat (1) 500000000000000]
  y3 := ![Coeff.rat (250000000687327) 500000000000000,Coeff.rat (1) 500000000000000,Coeff.rat (-249999998625347) 500000000000000,Coeff.rat (43678857500001) 500000000000000]
  i1 := Coeff.rat (1045673835853543) 1000000000000000
  i3 := Coeff.rat (21994429701731) 20000000000000

def frame00_0 : Frame := ⟨Coeff.rat (6007673) 5000000,Coeff.rat (3992327) 5000000,![Coeff.rat (1499830) 6007673,Coeff.rat (-7900010) 6007673,Coeff.rat (280683) 858239,Coeff.rat (6068648) 6007673],![Coeff.rat (11564199) 7984654,Coeff.rat (-230945) 7984654,Coeff.rat (-6280598) 3992327,Coeff.rat (-1675058) 3992327]⟩

theorem frame00_0_axes : frame00_0.axes=axes00_0 := by
  norm_num [frame00_0,Frame.axes,axes00_0]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve00_0 : Curve where
  right := bySign
    ![![Coeff.rat (7123593) 2500000,Coeff.rat (14203033) 5000000,Coeff.rat (44138051) 10000000,Coeff.rat (1089569) 500000,Coeff.rat (21684113) 5000000],![Coeff.rat (10638231) 5000000,Coeff.rat (20997601) 10000000,Coeff.rat (2618687) 2000000,Coeff.rat (7773523) 5000000,Coeff.rat (48468127) 10000000],![Coeff.rat (4370363) 5000000,Coeff.rat (2178807) 2500000,Coeff.rat (6156957) 10000000,Coeff.rat (745927) 10000000,Coeff.rat (11736947) 2500000],![Coeff.rat (8802707) 1250000,Coeff.rat (1123987) 100000,Coeff.rat (250399) 5000000,Coeff.rat (657343) 10000000,Coeff.rat (8020891) 10000000]]
    ![![Coeff.rat (1424513) 500000,Coeff.rat (186802) 78125,Coeff.rat (29107819) 10000000,Coeff.rat (910557) 10000000,Coeff.rat (572543) 10000000],![Coeff.rat (5614841) 2500000,Coeff.rat (5724351) 2500000,Coeff.rat (36269553) 10000000,Coeff.rat (6604009) 10000000,Coeff.rat (169479) 1000000],![Coeff.rat (9157843) 10000000,Coeff.rat (5221077) 5000000,Coeff.rat (3514499) 2000000,Coeff.rat (5462167) 2000000,Coeff.rat (3941937) 10000000],![Coeff.rat (79202799) 10000000,Coeff.rat (24394431) 2500000,Coeff.rat (504523) 10000000,Coeff.rat (329751) 2500000,Coeff.rat (1525443) 5000000]]
  left := bySign
    ![![Coeff.rat (107991) 156250,Coeff.rat (2083751) 2500000,Coeff.rat (293691) 5000000,Coeff.rat (405871) 200000,Coeff.rat (125109) 2500000],![Coeff.rat (4103899) 2000000,Coeff.rat (24341409) 10000000,Coeff.rat (11085917) 5000000,Coeff.rat (4431143) 2500000,Coeff.rat (46669) 312500],![Coeff.rat (27506951) 10000000,Coeff.rat (24540183) 10000000,Coeff.rat (476671) 156250,Coeff.rat (295001) 5000000,Coeff.rat (500523) 10000000],![Coeff.rat (119999607) 10000000,Coeff.rat (30091869) 10000000,Coeff.rat (98592469) 10000000,Coeff.rat (3097837) 10000000,Coeff.rat (3662787) 10000000]]
    ![![Coeff.rat (1555437) 2000000,Coeff.rat (257687) 312500,Coeff.rat (605643) 10000000,Coeff.rat (5028289) 10000000,Coeff.rat (6538501) 1250000],![Coeff.rat (10258369) 5000000,Coeff.rat (2539251) 1250000,Coeff.rat (2120747) 2500000,Coeff.rat (1599971) 10000000,Coeff.rat (3485761) 1250000],![Coeff.rat (28745263) 10000000,Coeff.rat (13706183) 5000000,Coeff.rat (38387221) 10000000,Coeff.rat (1309987) 5000000,Coeff.rat (2118497) 1250000],![Coeff.rat (117332527) 10000000,Coeff.rat (119384211) 10000000,Coeff.rat (87282273) 10000000,Coeff.rat (502803) 10000000,Coeff.rat (3227209) 10000000]]
  B := bySign
    ![![0,Coeff.rat (303) 10000000,Coeff.rat (29) 1000000,Coeff.rat (31) 1250000,Coeff.rat (641) 625000],![0,Coeff.rat (49) 10000000,Coeff.rat (47) 10000000,Coeff.rat (21) 2000000,Coeff.rat (10279) 10000000],![0,Coeff.rat (11) 2000000,Coeff.rat (13) 2000000,Coeff.rat (13) 1000000,Coeff.rat (1283) 1250000],![0,Coeff.rat (431) 2000000,Coeff.rat (2699) 2500000,Coeff.rat (20359) 2000000,Coeff.rat (10137) 10000000]]
    ![![0,Coeff.rat (7) 1000000,Coeff.rat (73) 10000000,Coeff.rat (201) 10000000,Coeff.rat (5181) 5000000],![0,Coeff.rat (41) 10000000,Coeff.rat (3) 625000,Coeff.rat (21) 2000000,Coeff.rat (2573) 2500000],![0,Coeff.rat (113) 5000000,Coeff.rat (289) 10000000,Coeff.rat (203) 10000000,Coeff.rat (2521) 2500000],![0,Coeff.rat (37539) 2000000,Coeff.rat (1629) 10000000,Coeff.rat (1123) 10000000,Coeff.rat (5551) 5000000]]
  E := bySign
    ![![Coeff.rat (123629) 5000000,Coeff.rat (371569) 10000000,Coeff.rat (17333) 10000000,Coeff.rat (147) 10000000,Coeff.rat (2950817) 5000000],![Coeff.rat (75363) 2500000,Coeff.rat (37121) 1250000,Coeff.rat (348671) 10000000,Coeff.rat (33) 10000000,Coeff.rat (552211) 2500000],![Coeff.rat (2539) 10000000,Coeff.rat (53) 5000000,Coeff.rat (9863) 2000000,Coeff.rat (7741) 1250000,Coeff.rat (7729537) 5000000],![Coeff.rat (64453) 2000000,Coeff.rat (531613) 5000000,Coeff.rat (309721) 2500000,Coeff.rat (2413351) 10000000,Coeff.rat (1088737) 5000000]]
    ![![Coeff.rat (12509) 500000,Coeff.rat (118233) 5000000,Coeff.rat (128423) 5000000,Coeff.rat (69439) 10000000,Coeff.rat (299903) 2000000],![Coeff.rat (314849) 10000000,Coeff.rat (273551) 10000000,Coeff.rat (45557) 1000000,Coeff.rat (18731) 10000000,Coeff.rat (989293) 10000000],![Coeff.rat (313) 1250000,Coeff.rat (4593) 400000,Coeff.rat (17311) 312500,Coeff.rat (9027) 10000000,Coeff.rat (88983) 1250000],![Coeff.rat (78099) 2500000,Coeff.rat (12201) 400000,Coeff.rat (6907) 10000000,Coeff.rat (527663) 2000000,Coeff.rat (347551) 10000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (253) 10000000,Coeff.rat (81) 2000000],![Coeff.rat (9) 10000000,Coeff.rat (31) 5000000],![Coeff.rat (1) 200000,Coeff.rat (99) 10000000],![Coeff.rat (25797) 2500000,Coeff.rat (369) 5000000]]
    ![![Coeff.rat (21) 5000000,Coeff.rat (43) 2500000],![Coeff.rat (29) 10000000,Coeff.rat (7) 1250000],![Coeff.rat (7) 1000000,Coeff.rat (89) 2500000],![Coeff.rat (1203) 5000000,Coeff.rat (49) 200000]]
  eta1 := bySign
    ![![Coeff.rat (31633547) 10000000,Coeff.rat (18118069) 5000000],![Coeff.rat (31939539) 5000000,Coeff.rat (7093863) 1000000],![Coeff.rat (1251977) 2000000,Coeff.rat (13509737) 5000000],![Coeff.rat (191) 50000,Coeff.rat (232681) 5000000]]
    ![![Coeff.rat (34713847) 10000000,Coeff.rat (14419) 1000000],![Coeff.rat (16952197) 2500000,Coeff.rat (11216643) 1250000],![Coeff.rat (17970783) 10000000,Coeff.rat (203767) 1000000],![Coeff.rat (1141) 5000000,Coeff.rat (2421) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (56144841) 2000000
  delta := Coeff.rat (59) 1000000
  scale := Coeff.rat (2553937) 2000000

def model00_0 := packModel frame00_0 schur00_0 curve00_0 bounds00

theorem squares00_0 : model00_0.Squares :=
  pack_squares good00_0 frame00_0_axes

def frame00_1 : Frame := ⟨Coeff.rat (13809969) 10000000,Coeff.rat (6190031) 10000000,![Coeff.rat (3146119) 13809969,Coeff.rat (-17082010) 13809969,Coeff.rat (2370139) 13809969,Coeff.rat (17434327) 13809969],![Coeff.rat (9276172) 6190031,Coeff.rat (-57730) 6190031,Coeff.rat (-11735060) 6190031,Coeff.rat (-211558) 6190031]⟩

theorem frame00_1_axes : frame00_1.axes=axes00_1 := by
  norm_num [frame00_1,Frame.axes,axes00_1]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve00_1 : Curve where
  right := bySign
    ![![Coeff.rat (2976893) 1000000,Coeff.rat (917321) 312500,Coeff.rat (7383269) 2000000,Coeff.rat (125213) 2500000,Coeff.rat (2670277) 5000000],![Coeff.rat (22960879) 10000000,Coeff.rat (1854767) 2500000,Coeff.rat (22940553) 10000000,Coeff.rat (31291) 625000,Coeff.rat (758659) 250000],![Coeff.rat (119887) 100000,Coeff.rat (1579277) 1000000,Coeff.rat (393151) 500000,Coeff.rat (550859) 10000000,Coeff.rat (499619) 5000000],![Coeff.rat (27279433) 5000000,Coeff.rat (82593511) 10000000,Coeff.rat (42562407) 10000000,Coeff.rat (798331) 2000000,Coeff.rat (37131091) 10000000]]
    ![![Coeff.rat (2892569) 1000000,Coeff.rat (29408413) 10000000,Coeff.rat (552901) 312500,Coeff.rat (107999) 2000000,Coeff.rat (50201) 250000],![Coeff.rat (22171629) 10000000,Coeff.rat (22033851) 10000000,Coeff.rat (12700411) 10000000,Coeff.rat (501141) 10000000,Coeff.rat (702919) 2000000],![Coeff.rat (12612481) 10000000,Coeff.rat (3013517) 2500000,Coeff.rat (16567417) 5000000,Coeff.rat (50103) 1000000,Coeff.rat (3315741) 10000000],![Coeff.rat (60668769) 10000000,Coeff.rat (69329463) 10000000,Coeff.rat (1311949) 500000,Coeff.rat (287751) 500000,Coeff.rat (4380187) 10000000]]
  left := bySign
    ![![Coeff.rat (15085137) 10000000,Coeff.rat (132311) 100000,Coeff.rat (2440861) 1250000,Coeff.rat (587019) 400000,Coeff.rat (36661) 156250],![Coeff.rat (1164201) 625000,Coeff.rat (13925977) 5000000,Coeff.rat (4300777) 2500000,Coeff.rat (546083) 10000000,Coeff.rat (6601) 15625],![Coeff.rat (31792451) 10000000,Coeff.rat (29716773) 5000000,Coeff.rat (311871) 5000000,Coeff.rat (649719) 10000000,Coeff.rat (622889) 2000000],![Coeff.rat (16553701) 2000000,Coeff.rat (12656879) 2500000,Coeff.rat (45164053) 10000000,Coeff.rat (773039) 2000000,Coeff.rat (1036051) 2500000]]
    ![![Coeff.rat (504903) 312500,Coeff.rat (14572653) 10000000,Coeff.rat (2045967) 2500000,Coeff.rat (626389) 10000000,Coeff.rat (725819) 10000000],![Coeff.rat (4519981) 2500000,Coeff.rat (8657577) 5000000,Coeff.rat (14865619) 10000000,Coeff.rat (250311) 5000000,Coeff.rat (10038857) 2500000],![Coeff.rat (7674847) 2500000,Coeff.rat (13292877) 2000000,Coeff.rat (4739751) 5000000,Coeff.rat (12527) 250000,Coeff.rat (284317) 2000000],![Coeff.rat (84329931) 10000000,Coeff.rat (29801207) 5000000,Coeff.rat (2079537) 625000,Coeff.rat (8232749) 10000000,Coeff.rat (35146639) 10000000]]
  B := bySign
    ![![0,Coeff.rat (329) 10000000,Coeff.rat (337) 10000000,Coeff.rat (63) 2000000,Coeff.rat (2549) 2500000],![0,Coeff.rat (143513) 10000000,Coeff.rat (9) 400000,Coeff.rat (77) 2500000,Coeff.rat (10327) 10000000],![0,Coeff.rat (26609) 625000,Coeff.rat (91) 2500000,Coeff.rat (249) 5000000,Coeff.rat (297) 200000],![0,Coeff.rat (26639) 5000000,Coeff.rat (797) 10000000,Coeff.rat (6543) 10000000,Coeff.rat (16) 15625]]
    ![![0,Coeff.rat (27) 1000000,Coeff.rat (37) 1250000,Coeff.rat (9) 250000,Coeff.rat (49667) 5000000],![0,Coeff.rat (769) 2500000,Coeff.rat (153) 10000000,Coeff.rat (101) 5000000,Coeff.rat (129) 125000],![0,Coeff.rat (150267) 5000000,Coeff.rat (463) 10000000,Coeff.rat (163) 2500000,Coeff.rat (205213) 10000000],![0,Coeff.rat (2101281) 2000000,Coeff.rat (311) 10000000,Coeff.rat (61) 2000000,Coeff.rat (16) 15625]]
  E := bySign
    ![![Coeff.rat (2557) 10000000,Coeff.rat (116843) 5000000,Coeff.rat (374079) 5000000,Coeff.rat (736699) 1000000,Coeff.rat (498733) 5000000],![Coeff.rat (9329) 1000000,Coeff.rat (24571) 2500000,Coeff.rat (4667) 625000,Coeff.rat (29979) 10000000,Coeff.rat (483561) 10000000],![Coeff.rat (67963) 10000000,Coeff.rat (1830459) 10000000,Coeff.rat (528839) 625000,Coeff.rat (2000943) 5000000,Coeff.rat (170313) 2000000],![Coeff.rat (65689) 5000000,Coeff.rat (20361) 2500000,Coeff.rat (65079) 5000000,Coeff.rat (1042961) 10000000,Coeff.rat (1046987) 10000000]]
    ![![Coeff.rat (1253) 5000000,Coeff.rat (9) 2000000,Coeff.rat (408071) 2500000,Coeff.rat (10202433) 10000000,Coeff.rat (613039) 10000000],![Coeff.rat (98909) 10000000,Coeff.rat (883) 125000,Coeff.rat (150271) 10000000,Coeff.rat (61) 78125,Coeff.rat (117863) 5000000],![Coeff.rat (33987) 5000000,Coeff.rat (73121) 1250000,Coeff.rat (9707) 156250,Coeff.rat (786619) 1000000,Coeff.rat (589609) 5000000],![Coeff.rat (48521) 5000000,Coeff.rat (184349) 10000000,Coeff.rat (125883) 10000000,Coeff.rat (564551) 10000000,Coeff.rat (398377) 5000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (8747) 5000000,Coeff.rat (267) 2500000],![Coeff.rat (17) 2500000,Coeff.rat (473) 10000000],![Coeff.rat (249) 5000000,Coeff.rat (753) 10000000],![Coeff.rat (71) 2500000,Coeff.rat (681) 10000000]]
    ![![Coeff.rat (1763) 10000000,Coeff.rat (1937) 10000000],![Coeff.rat (171) 10000000,Coeff.rat (307) 10000000],![Coeff.rat (3) 100000,Coeff.rat (663) 10000000],![Coeff.rat (477) 10000000,Coeff.rat (3) 80000]]
  eta1 := bySign
    ![![Coeff.rat (6403) 1000000,Coeff.rat (76523) 10000000],![Coeff.rat (17338257) 2000000,Coeff.rat (73232199) 10000000],![Coeff.rat (1434443) 5000000,Coeff.rat (51865919) 10000000],![Coeff.rat (19689) 5000000,Coeff.rat (741) 10000000]]
    ![![Coeff.rat (281) 2000000,Coeff.rat (1743) 10000000],![Coeff.rat (21893551) 2500000,Coeff.rat (22486863) 2500000],![Coeff.rat (29383) 1250000,Coeff.rat (35771) 5000000],![Coeff.rat (7) 78125,Coeff.rat (72117) 5000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (37496007) 5000000
  delta := Coeff.rat (3143) 10000000
  scale := Coeff.rat (2926223) 2000000

def model00_1 := packModel frame00_1 schur00_1 curve00_1 bounds00

theorem squares00_1 : model00_1.Squares :=
  pack_squares good00_1 frame00_1_axes

def frame00_2 : Frame := starFrame

theorem frame00_2_axes : frame00_2.axes=axes00_2 := starFrame_axes

def curve00_2 : Curve where
  right := bySign
    ![![starFlat,Coeff.rat (16555911) 10000000,Coeff.rat (15122653) 10000000,Coeff.rat (396749) 5000000,Coeff.rat (41496517) 10000000],![Coeff.rat (49) 20,Coeff.rat (58689183) 10000000,Coeff.rat (500299) 10000000,Coeff.rat (16220587) 2000000,Coeff.rat (11874589) 2500000],![Coeff.rat (34) 5,Coeff.rat (250457) 5000000,Coeff.rat (3643239) 2500000,Coeff.rat (521527) 10000000,Coeff.rat (131561) 2000000],![starSteep,Coeff.rat (9652261) 2500000,Coeff.rat (41412999) 10000000,Coeff.rat (17041269) 2500000,Coeff.rat (34413679) 5000000]]
    ![![starFlat,Coeff.rat (99209) 50000,Coeff.rat (22086537) 10000000,Coeff.rat (17933679) 10000000,Coeff.rat (1217943) 10000000],![Coeff.rat (6) 5,Coeff.rat (10889537) 10000000,Coeff.rat (2435561) 2500000,Coeff.rat (32626317) 10000000,Coeff.rat (413161) 1250000],![Coeff.rat (34) 5,Coeff.rat (59262499) 5000000,Coeff.rat (49631529) 5000000,Coeff.rat (501179) 10000000,Coeff.rat (582727) 5000000],![starSteep,Coeff.rat (6831667) 2000000,Coeff.rat (26451459) 10000000,Coeff.rat (112511677) 10000000,Coeff.rat (1832653) 10000000]]
  left := bySign
    ![![starFlat,Coeff.rat (19875191) 10000000,Coeff.rat (22639077) 10000000,Coeff.rat (3143777) 5000000,Coeff.rat (500489) 10000000],![starSteep,Coeff.rat (8490117) 2500000,Coeff.rat (16039771) 5000000,Coeff.rat (38962353) 10000000,Coeff.rat (33851) 312500],![Coeff.rat (34) 5,Coeff.rat (6254833) 625000,Coeff.rat (867937) 10000000,Coeff.rat (22049) 200000,Coeff.rat (1219757) 2500000],![Coeff.rat (6) 5,Coeff.rat (1903671) 2000000,Coeff.rat (8741919) 10000000,Coeff.rat (3292219) 2500000,Coeff.rat (505597) 10000000]]
    ![![starFlat,Coeff.rat (3307417) 2000000,Coeff.rat (14481661) 10000000,Coeff.rat (70989) 200000,Coeff.rat (4688359) 2500000],![starSteep,Coeff.rat (38854907) 10000000,Coeff.rat (3911389) 1000000,Coeff.rat (62893343) 10000000,Coeff.rat (4805911) 2500000],![Coeff.rat (34) 5,Coeff.rat (2503) 50000,Coeff.rat (20041) 400000,Coeff.rat (51766127) 10000000,Coeff.rat (510503) 10000000],![Coeff.rat (49) 20,Coeff.rat (4679871) 2500000,Coeff.rat (119999229) 10000000,Coeff.rat (119999177) 10000000,Coeff.rat (27279911) 10000000]]
  B := bySign
    ![![0,Coeff.rat (35849) 5000000,Coeff.rat (27) 1000000,Coeff.rat (409) 10000000,Coeff.rat (5089) 5000000],![0,Coeff.rat (1422799) 2500000,Coeff.rat (127) 10000000,Coeff.rat (117) 5000000,Coeff.rat (7711) 2000000],![0,Coeff.rat (36677469) 10000000,Coeff.rat (77) 500000,Coeff.rat (11713) 10000000,Coeff.rat (28167) 10000000],![0,Coeff.rat (2506231) 5000000,Coeff.rat (5273) 10000000,Coeff.rat (4727) 10000000,Coeff.rat (11381) 10000000]]
    ![![0,Coeff.rat (100929) 10000000,Coeff.rat (21) 2000000,Coeff.rat (139) 10000000,Coeff.rat (10209) 10000000],![0,Coeff.rat (6226729) 10000000,Coeff.rat (47) 1000000,Coeff.rat (821) 10000000,Coeff.rat (10329) 10000000],![0,Coeff.rat (2213837) 2000000,Coeff.rat (163) 2500000,Coeff.rat (1009) 10000000,Coeff.rat (4391) 1000000],![0,Coeff.rat (4733721) 10000000,Coeff.rat (159) 5000000,Coeff.rat (37) 1000000,Coeff.rat (36371) 5000000]]
  E := bySign
    ![![Coeff.rat (67) 5000000,Coeff.rat (19) 1250000,Coeff.rat (1759) 200000,Coeff.rat (56861) 10000000,Coeff.rat (8388879) 10000000],![Coeff.rat (436431) 5000000,Coeff.rat (4591843) 10000000,Coeff.rat (123) 10000000,Coeff.rat (14369) 10000000,Coeff.rat (70923) 500000],![Coeff.rat (1) 625000,Coeff.rat (7503) 250000,Coeff.rat (177189) 5000000,Coeff.rat (493671) 1000000,Coeff.rat (985211) 10000000],![Coeff.rat (7097) 10000000,Coeff.rat (7527) 1250000,Coeff.rat (1403) 312500,Coeff.rat (12633) 10000000,Coeff.rat (1829459) 1250000]]
    ![![Coeff.rat (4623) 5000000,Coeff.rat (121) 625000,Coeff.rat (121) 10000000,Coeff.rat (119) 10000000,Coeff.rat (4889) 31250],![Coeff.rat (1366649) 10000000,Coeff.rat (376257) 2000000,Coeff.rat (63641) 10000000,Coeff.rat (52697) 1250000,Coeff.rat (674041) 10000000],![Coeff.rat (3443) 500000,Coeff.rat (180377) 10000000,Coeff.rat (43) 2000000,Coeff.rat (37877) 2000000,Coeff.rat (4850779) 10000000],![Coeff.rat (87771) 10000000,Coeff.rat (15281) 2500000,Coeff.rat (14409) 2500000,Coeff.rat (782523) 10000000,Coeff.rat (515943) 5000000]]
  taper := ![true,true,false,true]
  eta0 := bySign
    ![![Coeff.rat (3) 250000,Coeff.rat (337) 10000000],![Coeff.rat (121) 5000000,Coeff.rat (41) 2000000],![Coeff.rat (37) 2500000,Coeff.rat (21) 156250],![Coeff.rat (253) 10000000,Coeff.rat (137) 2000000]]
    ![![Coeff.rat (1) 400000,Coeff.rat (17) 1250000],![Coeff.rat (13983) 10000000,Coeff.rat (291) 400000],![Coeff.rat (13) 5000000,Coeff.rat (7) 100000],![Coeff.rat (79) 2000000,Coeff.rat (771) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (29) 1250000,Coeff.rat (781) 5000000],![Coeff.rat (21339733) 5000000,Coeff.rat (5624961) 625000],![Coeff.rat (72930251) 10000000,Coeff.rat (1703) 10000000],![Coeff.rat (554927) 10000000,Coeff.rat (3827) 500000]]
    ![![Coeff.rat (4905657) 10000000,Coeff.rat (1585181) 5000000],![Coeff.rat (20281771) 5000000,Coeff.rat (3599599) 400000],![Coeff.rat (78769833) 10000000,Coeff.rat (7117) 2000000],![Coeff.rat (53) 1000000,Coeff.rat (397) 5000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,Coeff.rat (5) 4,0,0]
  add3 := bySign
    ![0,0,0,Coeff.rat (5) 4]
    ![0,0,0,0]
  beta := Coeff.rat (11386791) 1250000
  delta := Coeff.rat (2937931) 2000000
  scale := Coeff.rat (1) 1

def model00_2 := packModel frame00_2 schur00_2 curve00_2 bounds00

theorem squares00_2 : model00_2.Squares :=
  pack_squares good00_2 frame00_2_axes

def frame00_3 : Frame := ⟨Coeff.rat (5525721) 5000000,Coeff.rat (4474279) 5000000,![Coeff.rat (2437543) 11051442,Coeff.rat (-1590249) 1227938,Coeff.rat (1156843) 3683814,Coeff.rat (7489895) 5525721],![Coeff.rat (12993681) 8948558,Coeff.rat (141495) 8948558,Coeff.rat (-7030486) 4474279,Coeff.rat (-820357) 4474279]⟩

theorem frame00_3_axes : frame00_3.axes=axes00_3 := by
  norm_num [frame00_3,Frame.axes,axes00_3]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve00_3 : Curve where
  right := bySign
    ![![Coeff.rat (183782) 78125,Coeff.rat (11347149) 5000000,Coeff.rat (44928619) 10000000,Coeff.rat (945537) 10000000,Coeff.rat (742659) 400000],![Coeff.rat (21949313) 10000000,Coeff.rat (4094513) 2000000,Coeff.rat (6055311) 5000000,Coeff.rat (25261337) 10000000,Coeff.rat (23638349) 10000000],![Coeff.rat (14121663) 5000000,Coeff.rat (4238029) 2000000,Coeff.rat (5054923) 5000000,Coeff.rat (3417731) 10000000,Coeff.rat (2217591) 1250000],![Coeff.rat (57464197) 10000000,Coeff.rat (805123) 125000,Coeff.rat (1959467) 250000,Coeff.rat (21327) 400000,Coeff.rat (9982597) 10000000]]
    ![![Coeff.rat (11331169) 5000000,Coeff.rat (21437889) 10000000,Coeff.rat (33579081) 10000000,Coeff.rat (1426543) 5000000,Coeff.rat (1200051) 10000000],![Coeff.rat (20703433) 10000000,Coeff.rat (20075051) 10000000,Coeff.rat (16541073) 5000000,Coeff.rat (642377) 10000000,Coeff.rat (500921) 10000000],![Coeff.rat (6862469) 2500000,Coeff.rat (22647469) 10000000,Coeff.rat (19962623) 5000000,Coeff.rat (20828429) 10000000,Coeff.rat (5576481) 10000000],![Coeff.rat (12804399) 2500000,Coeff.rat (36017883) 5000000,Coeff.rat (13958949) 10000000,Coeff.rat (83879) 250000,Coeff.rat (26639) 78125]]
  left := bySign
    ![![Coeff.rat (8105959) 5000000,Coeff.rat (14317639) 10000000,Coeff.rat (14499319) 10000000,Coeff.rat (27062623) 10000000,Coeff.rat (86079) 400000],![Coeff.rat (27921811) 10000000,Coeff.rat (14302609) 5000000,Coeff.rat (1430973) 625000,Coeff.rat (387931) 400000,Coeff.rat (776173) 5000000],![Coeff.rat (2972259) 1000000,Coeff.rat (31168741) 10000000,Coeff.rat (24342283) 10000000,Coeff.rat (136281) 1250000,Coeff.rat (1091313) 10000000],![Coeff.rat (44994821) 10000000,Coeff.rat (2944677) 625000,Coeff.rat (55260583) 10000000,Coeff.rat (323593) 1250000,Coeff.rat (4298771) 10000000]]
    ![![Coeff.rat (14475921) 10000000,Coeff.rat (1255961) 1000000,Coeff.rat (2725833) 2500000,Coeff.rat (100127) 2000000,Coeff.rat (14498991) 10000000],![Coeff.rat (6691839) 2500000,Coeff.rat (24417411) 10000000,Coeff.rat (4135723) 5000000,Coeff.rat (245537) 2500000,Coeff.rat (53308221) 10000000],![Coeff.rat (28055689) 10000000,Coeff.rat (3848791) 1250000,Coeff.rat (32118693) 10000000,Coeff.rat (313817) 5000000,Coeff.rat (3316151) 2000000],![Coeff.rat (42153483) 10000000,Coeff.rat (10538001) 2500000,Coeff.rat (119870793) 10000000,Coeff.rat (534271) 10000000,Coeff.rat (353719) 500000]]
  B := bySign
    ![![0,Coeff.rat (291) 10000000,Coeff.rat (7) 250000,Coeff.rat (197) 10000000,Coeff.rat (509) 500000],![0,Coeff.rat (80789) 10000000,Coeff.rat (2899) 2500000,Coeff.rat (1551) 5000000,Coeff.rat (23459) 5000000],![0,Coeff.rat (163) 10000000,Coeff.rat (39) 2000000,Coeff.rat (297) 10000000,Coeff.rat (5153) 5000000],![0,Coeff.rat (1973) 200000,Coeff.rat (97) 2500000,Coeff.rat (70981) 10000000,Coeff.rat (2543) 2500000]]
    ![![0,Coeff.rat (337) 10000000,Coeff.rat (137) 5000000,Coeff.rat (347) 10000000,Coeff.rat (5219) 5000000],![0,Coeff.rat (3) 250000,Coeff.rat (117) 10000000,Coeff.rat (97) 5000000,Coeff.rat (2067) 2000000],![0,Coeff.rat (329) 10000000,Coeff.rat (359) 10000000,Coeff.rat (93) 2000000,Coeff.rat (5083) 5000000],![0,Coeff.rat (63721) 10000000,Coeff.rat (443) 1250000,Coeff.rat (23031) 2500000,Coeff.rat (2549) 2500000]]
  E := bySign
    ![![Coeff.rat (128149) 5000000,Coeff.rat (299447) 10000000,Coeff.rat (325609) 10000000,Coeff.rat (39683) 2000000,Coeff.rat (175643) 5000000],![Coeff.rat (156819) 5000000,Coeff.rat (2917) 80000,Coeff.rat (137369) 10000000,Coeff.rat (362053) 5000000,Coeff.rat (54869) 1000000],![Coeff.rat (1281) 5000000,Coeff.rat (491) 10000000,Coeff.rat (74203) 312500,Coeff.rat (50419) 10000000,Coeff.rat (31469) 125000],![Coeff.rat (8149) 250000,Coeff.rat (55169) 2000000,Coeff.rat (342813) 10000000,Coeff.rat (4969911) 10000000,Coeff.rat (1909109) 10000000]]
    ![![Coeff.rat (8061) 312500,Coeff.rat (182407) 5000000,Coeff.rat (22219) 10000000,Coeff.rat (186473) 5000000,Coeff.rat (315453) 2500000],![Coeff.rat (39671) 1250000,Coeff.rat (184127) 5000000,Coeff.rat (28211) 1000000,Coeff.rat (91) 10000000,Coeff.rat (568939) 2000000],![Coeff.rat (157) 625000,Coeff.rat (13601) 2500000,Coeff.rat (116757) 10000000,Coeff.rat (24377) 2500000,Coeff.rat (136633) 2500000],![Coeff.rat (328857) 10000000,Coeff.rat (60101) 2000000,Coeff.rat (34351) 5000000,Coeff.rat (3488597) 10000000,Coeff.rat (670453) 10000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (661) 10000000,Coeff.rat (27) 625000],![Coeff.rat (13) 2500000,Coeff.rat (631) 10000000],![Coeff.rat (79) 5000000,Coeff.rat (39) 1250000],![Coeff.rat (83) 10000000,Coeff.rat (213) 5000000]]
    ![![Coeff.rat (147) 10000000,Coeff.rat (93) 2000000],![Coeff.rat (83) 10000000,Coeff.rat (159) 10000000],![Coeff.rat (93) 5000000,Coeff.rat (583) 10000000],![Coeff.rat (157) 5000000,Coeff.rat (103) 2000000]]
  eta1 := bySign
    ![![Coeff.rat (8189533) 5000000,Coeff.rat (1208173) 1250000],![Coeff.rat (27375537) 5000000,Coeff.rat (33710077) 5000000],![Coeff.rat (6603) 10000000,Coeff.rat (2612569) 2500000],![Coeff.rat (29) 2000000,Coeff.rat (519) 10000000]]
    ![![Coeff.rat (1883139) 1000000,Coeff.rat (9822833) 10000000],![Coeff.rat (28524523) 5000000,Coeff.rat (73685373) 10000000],![Coeff.rat (5027) 5000000,Coeff.rat (869) 2000000],![Coeff.rat (47) 1250000,Coeff.rat (631) 10000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (297280423) 10000000
  delta := Coeff.rat (633081) 5000000
  scale := Coeff.rat (14026951) 10000000

def model00_3 := packModel frame00_3 schur00_3 curve00_3 bounds00

theorem squares00_3 : model00_3.Squares :=
  pack_squares good00_3 frame00_3_axes

def models00 : Fin 4 → Model := ![model00_0,model00_1,model00_2,model00_3]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.squares00_0
#print axioms KuramotoCore.Round12.SmallArc.squares00_1
#print axioms KuramotoCore.Round12.SmallArc.squares00_2
#print axioms KuramotoCore.Round12.SmallArc.squares00_3
