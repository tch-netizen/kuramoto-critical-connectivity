import SmallModelPack
import SmallSchur13

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open SmallSign

def bounds13 : Bounds where
  x0 := ![Coeff.rat (502708029875001) 500000000000000,Coeff.rat (251354014937501) 500000000000000,Coeff.rat (-453613116374999) 500000000000000,Coeff.rat (-153164189187499) 500000000000000]
  x1 := ![Coeff.rat (268020445675001) 500000000000000,Coeff.rat (478160574343751) 500000000000000,Coeff.rat (-190846687624999) 500000000000000,Coeff.rat (-404518204124999) 500000000000000]
  y1 := ![Coeff.rat (500000003777699) 1000000000000000,Coeff.rat (48830446901263) 500000000000000,Coeff.rat (-124999998111151) 250000000000000,Coeff.rat (1) 500000000000000]
  y3 := ![Coeff.rat (500000002686763) 1000000000000000,Coeff.rat (1) 500000000000000,Coeff.rat (-124999998656619) 250000000000000,Coeff.rat (48830446901263) 500000000000000]
  i1 := Coeff.rat (124662410771207) 125000000000000
  i3 := Coeff.rat (1102260895795291) 1000000000000000

def frame13_0 : Frame := ⟨Coeff.rat (11771107) 10000000,Coeff.rat (8228893) 10000000,![Coeff.rat (3495413) 11771107,Coeff.rat (-15387091) 11771107,Coeff.rat (3664374) 11771107,Coeff.rat (11767174) 11771107],![Coeff.rat (12737263) 8228893,Coeff.rat (48640) 8228893,Coeff.rat (-13188860) 8228893,Coeff.rat (-542487) 8228893]⟩

theorem frame13_0_axes : frame13_0.axes=axes13_0 := by
  norm_num [frame13_0,Frame.axes,axes13_0]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve13_0 : Curve where
  right := bySign
    ![![Coeff.rat (6668589) 2500000,Coeff.rat (37672319) 10000000,Coeff.rat (42614287) 10000000,Coeff.rat (501561) 10000000,Coeff.rat (13878291) 10000000],![Coeff.rat (11714979) 5000000,Coeff.rat (3170001) 1250000,Coeff.rat (568029) 10000000,Coeff.rat (7621869) 2500000,Coeff.rat (48660013) 10000000],![Coeff.rat (11270827) 10000000,Coeff.rat (329011) 5000000,Coeff.rat (810437) 625000,Coeff.rat (262761) 5000000,Coeff.rat (3478809) 2000000],![Coeff.rat (39678253) 5000000,Coeff.rat (65991413) 10000000,Coeff.rat (105570419) 10000000,Coeff.rat (502397) 10000000,Coeff.rat (13968153) 10000000]]
    ![![Coeff.rat (30851359) 10000000,Coeff.rat (27473671) 10000000,Coeff.rat (26496087) 10000000,Coeff.rat (14303293) 10000000,Coeff.rat (2790641) 10000000],![Coeff.rat (20752497) 10000000,Coeff.rat (4512639) 2000000,Coeff.rat (16881877) 5000000,Coeff.rat (502387) 10000000,Coeff.rat (1480223) 5000000],![Coeff.rat (8968153) 10000000,Coeff.rat (76497) 1250000,Coeff.rat (174903) 62500,Coeff.rat (571121) 10000000,Coeff.rat (5768057) 10000000],![Coeff.rat (94329267) 10000000,Coeff.rat (46704359) 5000000,Coeff.rat (1172107) 10000000,Coeff.rat (721281) 2500000,Coeff.rat (3644039) 10000000]]
  left := bySign
    ![![Coeff.rat (8073537) 10000000,Coeff.rat (959589) 1000000,Coeff.rat (97047) 156250,Coeff.rat (17433217) 10000000,Coeff.rat (930393) 5000000],![Coeff.rat (157621) 78125,Coeff.rat (2527181) 1250000,Coeff.rat (6498719) 2000000,Coeff.rat (145221) 2000000,Coeff.rat (156951) 1250000],![Coeff.rat (14947997) 5000000,Coeff.rat (28519299) 10000000,Coeff.rat (11962237) 5000000,Coeff.rat (25109) 500000,Coeff.rat (636637) 1250000],![Coeff.rat (59999407) 5000000,Coeff.rat (4212319) 400000,Coeff.rat (62887) 1250000,Coeff.rat (125631) 2500000,Coeff.rat (3355189) 10000000]]
    ![![Coeff.rat (1906517) 2000000,Coeff.rat (9878133) 10000000,Coeff.rat (1001613) 1250000,Coeff.rat (512467) 10000000,Coeff.rat (560211) 400000],![Coeff.rat (22929889) 10000000,Coeff.rat (5472213) 2500000,Coeff.rat (251063) 5000000,Coeff.rat (5818349) 5000000,Coeff.rat (24544981) 5000000],![Coeff.rat (289411) 100000,Coeff.rat (72477) 62500,Coeff.rat (21334637) 2500000,Coeff.rat (5047) 100000,Coeff.rat (21526539) 10000000],![Coeff.rat (29999611) 2500000,Coeff.rat (59999089) 5000000,Coeff.rat (51507) 1000000,Coeff.rat (274653) 5000000,Coeff.rat (4804813) 10000000]]
  B := bySign
    ![![0,Coeff.rat (679) 10000000,Coeff.rat (391) 5000000,Coeff.rat (467) 5000000,Coeff.rat (8281) 1000000],![0,Coeff.rat (5191) 10000000,Coeff.rat (301) 2000000,Coeff.rat (2211) 2500000,Coeff.rat (2473) 625000],![0,Coeff.rat (177) 2000000,Coeff.rat (521) 5000000,Coeff.rat (1077) 10000000,Coeff.rat (2767) 2500000],![0,Coeff.rat (551) 5000000,Coeff.rat (107) 1000000,Coeff.rat (213) 2000000,Coeff.rat (641) 625000]]
    ![![0,Coeff.rat (23) 200000,Coeff.rat (1109) 10000000,Coeff.rat (1077) 10000000,Coeff.rat (11069) 10000000],![0,Coeff.rat (4901) 5000000,Coeff.rat (217) 2000000,Coeff.rat (267) 2500000,Coeff.rat (11067) 10000000],![0,Coeff.rat (111) 2000000,Coeff.rat (903) 10000000,Coeff.rat (1153) 5000000,Coeff.rat (1593) 1250000],![0,Coeff.rat (1079) 2500000,Coeff.rat (463) 250000,Coeff.rat (65737) 10000000,Coeff.rat (100669) 10000000]]
  E := bySign
    ![![Coeff.rat (4883) 156250,Coeff.rat (195127) 5000000,Coeff.rat (580503) 10000000,Coeff.rat (206793) 10000000,Coeff.rat (475813) 10000000],![Coeff.rat (76203) 2500000,Coeff.rat (319879) 10000000,Coeff.rat (43277) 1250000,Coeff.rat (279559) 10000000,Coeff.rat (710801) 10000000],![Coeff.rat (1299) 5000000,Coeff.rat (213) 10000000,Coeff.rat (2948727) 10000000,Coeff.rat (487) 10000000,Coeff.rat (1270723) 10000000],![Coeff.rat (145741) 5000000,Coeff.rat (123) 156250,Coeff.rat (17711) 500000,Coeff.rat (11649291) 10000000,Coeff.rat (189809) 1250000]]
    ![![Coeff.rat (256651) 10000000,Coeff.rat (371907) 10000000,Coeff.rat (19703) 10000000,Coeff.rat (395411) 5000000,Coeff.rat (23271) 625000],![Coeff.rat (152349) 5000000,Coeff.rat (317889) 10000000,Coeff.rat (37269) 1000000,Coeff.rat (533) 10000000,Coeff.rat (1932333) 10000000],![Coeff.rat (2821) 10000000,Coeff.rat (55637) 10000000,Coeff.rat (131) 15625,Coeff.rat (3363) 1000000,Coeff.rat (36221) 2500000],![Coeff.rat (256667) 10000000,Coeff.rat (8757) 5000000,Coeff.rat (1714343) 5000000,Coeff.rat (1881631) 10000000,Coeff.rat (350847) 5000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (359) 5000000,Coeff.rat (891) 10000000],![Coeff.rat (231) 5000000,Coeff.rat (41) 400000],![Coeff.rat (43) 500000,Coeff.rat (571) 5000000],![Coeff.rat (1187) 5000000,Coeff.rat (18013) 10000000]]
    ![![Coeff.rat (737) 10000000,Coeff.rat (1333) 10000000],![Coeff.rat (133) 2500000,Coeff.rat (117) 1000000],![Coeff.rat (877) 10000000,Coeff.rat (1017) 10000000],![Coeff.rat (1573) 2000000,Coeff.rat (473) 2500000]]
  eta1 := bySign
    ![![Coeff.rat (89998009) 10000000,Coeff.rat (89997743) 10000000],![Coeff.rat (89998541) 10000000,Coeff.rat (44998593) 5000000],![Coeff.rat (89997631) 10000000,Coeff.rat (44998603) 5000000],![Coeff.rat (1317) 5000000,Coeff.rat (361) 312500]]
    ![![Coeff.rat (44998939) 5000000,Coeff.rat (89996783) 10000000],![Coeff.rat (89998049) 10000000,Coeff.rat (44998567) 5000000],![Coeff.rat (89998007) 10000000,Coeff.rat (17999527) 2000000],![Coeff.rat (29568691) 10000000,Coeff.rat (1171) 5000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (64769359) 2500000
  delta := Coeff.rat (5739) 10000000
  scale := Coeff.rat (2947313) 2000000

def model13_0 := packModel frame13_0 schur13_0 curve13_0 bounds13

theorem squares13_0 : model13_0.Squares :=
  pack_squares good13_0 frame13_0_axes

def frame13_1 : Frame := ⟨Coeff.rat (5059149) 5000000,Coeff.rat (4940851) 5000000,![Coeff.rat (1348987) 5059149,Coeff.rat (-4706499) 3372766,Coeff.rat (1459622) 5059149,Coeff.rat (13172519) 10118298],![Coeff.rat (6920202) 4940851,Coeff.rat (-2670125) 9881702,Coeff.rat (-5573563) 4940851,Coeff.rat (-1985517) 4940851]⟩

theorem frame13_1_axes : frame13_1.axes=axes13_1 := by
  norm_num [frame13_1,Frame.axes,axes13_1]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve13_1 : Curve where
  right := bySign
    ![![Coeff.rat (2837147) 1250000,Coeff.rat (28420937) 10000000,Coeff.rat (475249) 500000,Coeff.rat (100651) 2000000,Coeff.rat (5879939) 2500000],![Coeff.rat (18071173) 10000000,Coeff.rat (2497877) 2500000,Coeff.rat (524107) 10000000,Coeff.rat (45464431) 5000000,Coeff.rat (16647531) 10000000],![Coeff.rat (1099581) 500000,Coeff.rat (36566353) 10000000,Coeff.rat (502393) 10000000,Coeff.rat (25119) 500000,Coeff.rat (1500429) 1250000],![Coeff.rat (2716779) 400000,Coeff.rat (4011969) 400000,Coeff.rat (62233663) 10000000,Coeff.rat (141863) 2500000,Coeff.rat (1522341) 2000000]]
    ![![Coeff.rat (12124673) 5000000,Coeff.rat (20319001) 10000000,Coeff.rat (25912871) 10000000,Coeff.rat (502411) 10000000,Coeff.rat (683391) 2500000],![Coeff.rat (3349879) 2500000,Coeff.rat (872509) 312500,Coeff.rat (172261) 250000,Coeff.rat (1513023) 10000000,Coeff.rat (109303) 625000],![Coeff.rat (94112231) 10000000,Coeff.rat (501231) 10000000,Coeff.rat (65825883) 10000000,Coeff.rat (298403) 5000000,Coeff.rat (1303297) 10000000],![Coeff.rat (7825483) 1250000,Coeff.rat (356686) 78125,Coeff.rat (503683) 10000000,Coeff.rat (9180369) 10000000,Coeff.rat (2431237) 10000000]]
  left := bySign
    ![![Coeff.rat (2929639) 2500000,Coeff.rat (839531) 1000000,Coeff.rat (27376961) 10000000,Coeff.rat (154579) 2500000,Coeff.rat (265327) 2000000],![Coeff.rat (21353813) 10000000,Coeff.rat (5806571) 2500000,Coeff.rat (26486467) 10000000,Coeff.rat (540611) 10000000,Coeff.rat (284959) 2500000],![Coeff.rat (46896601) 10000000,Coeff.rat (17679739) 5000000,Coeff.rat (62913) 1250000,Coeff.rat (125609) 2500000,Coeff.rat (4217813) 10000000],![Coeff.rat (12765499) 10000000,Coeff.rat (150753) 2000000,Coeff.rat (42294139) 5000000,Coeff.rat (557027) 2500000,Coeff.rat (4044053) 10000000]]
    ![![Coeff.rat (2450403) 2500000,Coeff.rat (3928507) 5000000,Coeff.rat (7619759) 10000000,Coeff.rat (251189) 5000000,Coeff.rat (115801) 50000],![Coeff.rat (2257823) 1000000,Coeff.rat (16473881) 10000000,Coeff.rat (31777807) 10000000,Coeff.rat (255163) 5000000,Coeff.rat (11482679) 5000000],![Coeff.rat (7070029) 2000000,Coeff.rat (6669851) 1000000,Coeff.rat (125307) 2500000,Coeff.rat (504383) 10000000,Coeff.rat (11951249) 5000000],![Coeff.rat (44427319) 10000000,Coeff.rat (32294549) 10000000,Coeff.rat (251193) 5000000,Coeff.rat (251197) 5000000,Coeff.rat (21793) 62500]]
  B := bySign
    ![![0,Coeff.rat (1037) 10000000,Coeff.rat (1181) 10000000,Coeff.rat (2773) 5000000,Coeff.rat (477) 100000],![0,Coeff.rat (47) 400000,Coeff.rat (221) 2000000,Coeff.rat (2211) 10000000,Coeff.rat (326) 78125],![0,Coeff.rat (533) 5000000,Coeff.rat (213) 2000000,Coeff.rat (133) 1250000,Coeff.rat (35319) 10000000],![0,Coeff.rat (769) 5000000,Coeff.rat (4929) 5000000,Coeff.rat (31223) 5000000,Coeff.rat (321) 312500]]
    ![![0,Coeff.rat (1073) 10000000,Coeff.rat (1071) 10000000,Coeff.rat (267) 2500000,Coeff.rat (2767) 2500000],![0,Coeff.rat (9431) 5000000,Coeff.rat (11741) 10000000,Coeff.rat (6719) 2500000,Coeff.rat (10699) 2500000],![0,Coeff.rat (553) 10000000,Coeff.rat (11) 125000,Coeff.rat (849) 2500000,Coeff.rat (49613) 10000000],![0,Coeff.rat (107) 1000000,Coeff.rat (213) 2000000,Coeff.rat (1087) 10000000,Coeff.rat (57299) 5000000]]
  E := bySign
    ![![Coeff.rat (2961) 100000,Coeff.rat (84471) 2500000,Coeff.rat (373707) 10000000,Coeff.rat (10813) 500000,Coeff.rat (401557) 10000000],![Coeff.rat (34759) 1000000,Coeff.rat (88517) 2500000,Coeff.rat (349403) 10000000,Coeff.rat (69943) 2000000,Coeff.rat (27187) 500000],![Coeff.rat (35233) 10000000,Coeff.rat (59439) 200000,Coeff.rat (8622477) 10000000,Coeff.rat (3483671) 10000000,Coeff.rat (131203) 5000000],![Coeff.rat (297171) 10000000,Coeff.rat (407083) 10000000,Coeff.rat (78291) 2500000,Coeff.rat (868881) 10000000,Coeff.rat (720367) 5000000]]
    ![![Coeff.rat (310151) 10000000,Coeff.rat (309011) 10000000,Coeff.rat (49061) 1250000,Coeff.rat (83) 1000000,Coeff.rat (1337113) 10000000],![Coeff.rat (26237) 500000,Coeff.rat (14997) 5000000,Coeff.rat (1313213) 10000000,Coeff.rat (317433) 10000000,Coeff.rat (126829) 2000000],![Coeff.rat (2813) 10000000,Coeff.rat (389363) 10000000,Coeff.rat (452511) 10000000,Coeff.rat (209873) 10000000,Coeff.rat (2465871) 5000000],![Coeff.rat (132469) 5000000,Coeff.rat (3377) 5000000,Coeff.rat (538997) 625000,Coeff.rat (363) 5000000,Coeff.rat (38551) 625000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (479) 400000,Coeff.rat (669) 2500000],![Coeff.rat (321) 2500000,Coeff.rat (649) 5000000],![Coeff.rat (2293) 10000000,Coeff.rat (1051) 5000000],![Coeff.rat (20028271) 2500000,Coeff.rat (44978391) 5000000]]
    ![![Coeff.rat (329) 2500000,Coeff.rat (876679) 312500],![Coeff.rat (21063) 10000000,Coeff.rat (1387) 2500000],![Coeff.rat (41) 625000,Coeff.rat (1251) 10000000],![Coeff.rat (107) 200000,Coeff.rat (2069) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (2019551) 250000,Coeff.rat (1707) 5000000],![Coeff.rat (89996919) 10000000,Coeff.rat (89996869) 10000000],![Coeff.rat (281) 1250000,Coeff.rat (129) 625000],![Coeff.rat (9884597) 10000000,Coeff.rat (21169) 10000000]]
    ![![Coeff.rat (89996849) 10000000,Coeff.rat (15485711) 2500000],![Coeff.rat (9569) 5000000,Coeff.rat (189) 500000],![Coeff.rat (22499603) 2500000,Coeff.rat (9363) 5000000],![Coeff.rat (2833) 5000000,Coeff.rat (1073) 5000000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (142916119) 5000000
  delta := Coeff.rat (19149) 10000000
  scale := Coeff.rat (465909) 312500

def model13_1 := packModel frame13_1 schur13_1 curve13_1 bounds13

theorem squares13_1 : model13_1.Squares :=
  pack_squares good13_1 frame13_1_axes

def frame13_2 : Frame := ⟨Coeff.rat (4978181) 5000000,Coeff.rat (5021819) 5000000,![Coeff.rat (1052005) 4978181,Coeff.rat (-13936801) 9956362,Coeff.rat (1688569) 4978181,Coeff.rat (13479785) 9956362],![Coeff.rat (13947897) 10043638,Coeff.rat (-2562027) 10043638,Coeff.rat (-6802069) 5021819,Coeff.rat (-1701933) 5021819]⟩

theorem frame13_2_axes : frame13_2.axes=axes13_2 := by
  norm_num [frame13_2,Frame.axes,axes13_2]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve13_2 : Curve where
  right := bySign
    ![![Coeff.rat (19902401) 10000000,Coeff.rat (10567623) 5000000,Coeff.rat (2619147) 2000000,Coeff.rat (515403) 10000000,Coeff.rat (19914167) 10000000],![Coeff.rat (17837947) 10000000,Coeff.rat (473363) 1000000,Coeff.rat (589029) 10000000,Coeff.rat (42463113) 10000000,Coeff.rat (5904271) 1250000],![Coeff.rat (15183041) 5000000,Coeff.rat (7444679) 5000000,Coeff.rat (596367) 5000000,Coeff.rat (1210277) 10000000,Coeff.rat (791717) 5000000],![Coeff.rat (9368691) 2000000,Coeff.rat (60845977) 10000000,Coeff.rat (51473081) 10000000,Coeff.rat (60787743) 10000000,Coeff.rat (953017) 625000]]
    ![![Coeff.rat (4267811) 2000000,Coeff.rat (4167033) 2000000,Coeff.rat (26884667) 10000000,Coeff.rat (502407) 10000000,Coeff.rat (251207) 5000000],![Coeff.rat (2001553) 2000000,Coeff.rat (25545501) 10000000,Coeff.rat (735573) 1250000,Coeff.rat (317307) 5000000,Coeff.rat (435593) 5000000],![Coeff.rat (119828547) 10000000,Coeff.rat (5557743) 2500000,Coeff.rat (152337) 100000,Coeff.rat (117808021) 10000000,Coeff.rat (1987467) 5000000],![Coeff.rat (4110849) 1000000,Coeff.rat (22030139) 5000000,Coeff.rat (29925857) 10000000,Coeff.rat (134937) 2500000,Coeff.rat (1636101) 10000000]]
  left := bySign
    ![![Coeff.rat (8392777) 5000000,Coeff.rat (15364669) 10000000,Coeff.rat (12981463) 5000000,Coeff.rat (1185661) 10000000,Coeff.rat (125547) 625000],![Coeff.rat (25745327) 10000000,Coeff.rat (1494853) 625000,Coeff.rat (222281) 78125,Coeff.rat (502391) 10000000,Coeff.rat (125597) 2500000],![Coeff.rat (2902533) 400000,Coeff.rat (8214317) 10000000,Coeff.rat (264423) 5000000,Coeff.rat (3259907) 5000000,Coeff.rat (343827) 2500000],![Coeff.rat (5546921) 5000000,Coeff.rat (62144) 78125,Coeff.rat (240831) 62500,Coeff.rat (31558649) 5000000,Coeff.rat (3851241) 10000000]]
    ![![Coeff.rat (15098671) 10000000,Coeff.rat (13906113) 10000000,Coeff.rat (73867) 1250000,Coeff.rat (1031223) 500000,Coeff.rat (1214239) 400000],![Coeff.rat (3399207) 1250000,Coeff.rat (2409997) 1000000,Coeff.rat (7579613) 2000000,Coeff.rat (502547) 10000000,Coeff.rat (4427113) 2000000],![Coeff.rat (12049523) 2500000,Coeff.rat (119680169) 10000000,Coeff.rat (372439) 5000000,Coeff.rat (326539) 2500000,Coeff.rat (1210099) 312500],![Coeff.rat (9509117) 2500000,Coeff.rat (20742257) 2500000,Coeff.rat (514877) 10000000,Coeff.rat (503423) 10000000,Coeff.rat (10555359) 10000000]]
  B := bySign
    ![![0,Coeff.rat (2663) 10000000,Coeff.rat (4379) 10000000,Coeff.rat (1183) 500000,Coeff.rat (1651) 250000],![0,Coeff.rat (1801) 10000000,Coeff.rat (23) 200000,Coeff.rat (1081) 10000000,Coeff.rat (5533) 5000000],![0,Coeff.rat (2273) 10000000,Coeff.rat (409) 500000,Coeff.rat (1023) 1000000,Coeff.rat (15371) 2500000],![0,Coeff.rat (99) 5000000,Coeff.rat (141) 10000000,Coeff.rat (7) 625000,Coeff.rat (10057) 10000000]]
    ![![0,Coeff.rat (29) 200000,Coeff.rat (1251) 10000000,Coeff.rat (553) 5000000,Coeff.rat (5537) 5000000],![0,Coeff.rat (61) 400000,Coeff.rat (1337) 10000000,Coeff.rat (301) 625000,Coeff.rat (24583) 10000000],![0,Coeff.rat (47) 5000000,Coeff.rat (9) 10000000,Coeff.rat (3) 10000000,Coeff.rat (5001) 5000000],![0,Coeff.rat (977) 10000000,Coeff.rat (269) 2500000,Coeff.rat (503) 2000000,Coeff.rat (1371) 200000]]
  E := bySign
    ![![Coeff.rat (134723) 5000000,Coeff.rat (35343) 1250000,Coeff.rat (294633) 10000000,Coeff.rat (1993) 62500,Coeff.rat (430901) 10000000],![Coeff.rat (30693) 1000000,Coeff.rat (158443) 5000000,Coeff.rat (147301) 5000000,Coeff.rat (112523) 10000000,Coeff.rat (2040939) 10000000],![Coeff.rat (333) 1250000,Coeff.rat (7575631) 5000000,Coeff.rat (3910551) 5000000,Coeff.rat (180671) 500000,Coeff.rat (624223) 2000000],![Coeff.rat (163891) 5000000,Coeff.rat (58633) 1000000,Coeff.rat (634537) 10000000,Coeff.rat (292451) 10000000,Coeff.rat (1407249) 10000000]]
    ![![Coeff.rat (2178) 78125,Coeff.rat (5541) 156250,Coeff.rat (26221) 2000000,Coeff.rat (131) 1250000,Coeff.rat (2570429) 5000000],![Coeff.rat (21647) 625000,Coeff.rat (385739) 10000000,Coeff.rat (10099) 2500000,Coeff.rat (2383513) 10000000,Coeff.rat (363197) 5000000],![Coeff.rat (27671) 10000000,Coeff.rat (175737) 5000000,Coeff.rat (250783) 10000000,Coeff.rat (1) 10000000,Coeff.rat (508821) 5000000],![Coeff.rat (323237) 10000000,Coeff.rat (308887) 10000000,Coeff.rat (9719) 2500000,Coeff.rat (1541231) 2500000,Coeff.rat (635351) 5000000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (139) 1250000,Coeff.rat (2939) 10000000],![Coeff.rat (2609) 10000000,Coeff.rat (2393) 10000000],![Coeff.rat (159) 1250000,Coeff.rat (1939) 10000000],![Coeff.rat (37067311) 5000000,Coeff.rat (44990623) 5000000]]
    ![![Coeff.rat (239) 1000000,Coeff.rat (26508379) 5000000],![Coeff.rat (22829) 10000000,Coeff.rat (3467) 10000000],![Coeff.rat (39) 625000,Coeff.rat (61) 1250000],![Coeff.rat (821) 5000000,Coeff.rat (1911) 10000000]]
  eta1 := bySign
    ![![Coeff.rat (17999483) 2000000,Coeff.rat (19) 40000],![Coeff.rat (4008909) 625000,Coeff.rat (19245411) 2500000],![Coeff.rat (14779) 10000000,Coeff.rat (133) 500000],![Coeff.rat (3966083) 2500000,Coeff.rat (8813) 5000000]]
    ![![Coeff.rat (17013587) 2000000,Coeff.rat (2387) 10000000],![Coeff.rat (6190761) 2500000,Coeff.rat (1739) 5000000],![Coeff.rat (89998537) 10000000,Coeff.rat (89998919) 10000000],![Coeff.rat (7163) 10000000,Coeff.rat (267) 1250000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (16947911) 625000
  delta := Coeff.rat (11393) 1000000
  scale := Coeff.rat (8787147) 5000000

def model13_2 := packModel frame13_2 schur13_2 curve13_2 bounds13

theorem squares13_2 : model13_2.Squares :=
  pack_squares good13_2 frame13_2_axes

def frame13_3 : Frame := ⟨Coeff.rat (1012203) 1000000,Coeff.rat (987797) 1000000,![Coeff.rat (1419149) 10122030,Coeff.rat (-13760431) 10122030,Coeff.rat (4041479) 10122030,Coeff.rat (3215927) 2024406],![Coeff.rat (13917613) 9877970,Coeff.rat (-1504273) 4938985,Coeff.rat (-5547311) 4938985,Coeff.rat (-814972) 4938985]⟩

theorem frame13_3_axes : frame13_3.axes=axes13_3 := by
  norm_num [frame13_3,Frame.axes,axes13_3]
  constructor <;> funext i <;> fin_cases i <;> norm_num

def curve13_3 : Curve where
  right := bySign
    ![![Coeff.rat (329523) 200000,Coeff.rat (2525477) 2000000,Coeff.rat (4098017) 2500000,Coeff.rat (503487) 10000000,Coeff.rat (11398887) 5000000],![Coeff.rat (906157) 500000,Coeff.rat (2220427) 5000000,Coeff.rat (36717) 625000,Coeff.rat (22596839) 5000000,Coeff.rat (40517509) 10000000],![Coeff.rat (43586217) 10000000,Coeff.rat (501761) 10000000,Coeff.rat (4087887) 5000000,Coeff.rat (3110533) 10000000,Coeff.rat (2212633) 10000000],![Coeff.rat (5339339) 1250000,Coeff.rat (2255649) 1000000,Coeff.rat (1266689) 156250,Coeff.rat (8949873) 1000000,Coeff.rat (3316541) 2000000]]
    ![![Coeff.rat (3743221) 2500000,Coeff.rat (15603549) 10000000,Coeff.rat (5695311) 2500000,Coeff.rat (3648713) 2500000,Coeff.rat (1258533) 10000000],![Coeff.rat (197779) 312500,Coeff.rat (2339099) 2000000,Coeff.rat (4997211) 5000000,Coeff.rat (506773) 10000000,Coeff.rat (62809) 1250000],![Coeff.rat (119458409) 10000000,Coeff.rat (57263879) 5000000,Coeff.rat (250579) 5000000,Coeff.rat (125507) 2500000,Coeff.rat (3920359) 10000000],![Coeff.rat (170807) 40000,Coeff.rat (43320017) 10000000,Coeff.rat (69829397) 10000000,Coeff.rat (503679) 10000000,Coeff.rat (3366823) 10000000]]
  left := bySign
    ![![Coeff.rat (21036463) 10000000,Coeff.rat (10269651) 5000000,Coeff.rat (22383147) 10000000,Coeff.rat (6373381) 5000000,Coeff.rat (2630321) 10000000],![Coeff.rat (36250671) 10000000,Coeff.rat (2089129) 625000,Coeff.rat (3398913) 2000000,Coeff.rat (1137119) 312500,Coeff.rat (327781) 2500000],![Coeff.rat (90135533) 10000000,Coeff.rat (39173) 312500,Coeff.rat (2651101) 10000000,Coeff.rat (1541661) 5000000,Coeff.rat (6184411) 10000000],![Coeff.rat (2266229) 2500000,Coeff.rat (10167651) 10000000,Coeff.rat (10300181) 10000000,Coeff.rat (5381083) 2000000,Coeff.rat (619751) 1250000]]
    ![![Coeff.rat (22318823) 10000000,Coeff.rat (24527489) 10000000,Coeff.rat (7673463) 10000000,Coeff.rat (823547) 625000,Coeff.rat (1505521) 625000],![Coeff.rat (257328) 78125,Coeff.rat (21580661) 5000000,Coeff.rat (7224117) 2500000,Coeff.rat (502093) 10000000,Coeff.rat (3127223) 1250000],![Coeff.rat (31499637) 10000000,Coeff.rat (13276797) 1250000,Coeff.rat (6018) 15625,Coeff.rat (501947) 10000000,Coeff.rat (652377) 10000000],![Coeff.rat (310267) 125000,Coeff.rat (95911991) 10000000,Coeff.rat (129583) 20000,Coeff.rat (62807) 1250000,Coeff.rat (3236421) 2500000]]
  B := bySign
    ![![0,Coeff.rat (5151) 10000000,Coeff.rat (567) 5000000,Coeff.rat (339) 2500000,Coeff.rat (125367) 10000000],![0,Coeff.rat (2069) 5000000,Coeff.rat (1131) 10000000,Coeff.rat (537) 5000000,Coeff.rat (53631) 10000000],![0,Coeff.rat (3709) 5000000,Coeff.rat (14497) 5000000,Coeff.rat (35747) 10000000,Coeff.rat (26071) 10000000],![0,Coeff.rat (1149) 10000000,Coeff.rat (551) 5000000,Coeff.rat (269) 2500000,Coeff.rat (1021) 1000000]]
    ![![0,Coeff.rat (1707) 10000000,Coeff.rat (1081) 10000000,Coeff.rat (1073) 10000000,Coeff.rat (50951) 10000000],![0,Coeff.rat (1737) 10000000,Coeff.rat (979) 10000000,Coeff.rat (1061) 10000000,Coeff.rat (1107) 1000000],![0,Coeff.rat (117) 2000000,Coeff.rat (193) 2500000,Coeff.rat (499) 5000000,Coeff.rat (2463) 125000],![0,Coeff.rat (2731) 10000000,Coeff.rat (1201) 10000000,Coeff.rat (1073) 10000000,Coeff.rat (8547) 625000]]
  E := bySign
    ![![Coeff.rat (133929) 10000000,Coeff.rat (178441) 5000000,Coeff.rat (153021) 10000000,Coeff.rat (156363) 2500000,Coeff.rat (472379) 10000000],![Coeff.rat (266033) 10000000,Coeff.rat (39851) 1250000,Coeff.rat (1247) 2500000,Coeff.rat (416449) 5000000,Coeff.rat (261447) 5000000],![Coeff.rat (95049) 10000000,Coeff.rat (1693757) 1000000,Coeff.rat (6123337) 10000000,Coeff.rat (63487) 5000000,Coeff.rat (29021) 250000],![Coeff.rat (63301) 5000000,Coeff.rat (4779) 312500,Coeff.rat (20821) 2000000,Coeff.rat (947151) 10000000,Coeff.rat (29121) 625000]]
    ![![Coeff.rat (16619) 1250000,Coeff.rat (967) 62500,Coeff.rat (205383) 10000000,Coeff.rat (1509) 10000000,Coeff.rat (569009) 10000000],![Coeff.rat (264127) 10000000,Coeff.rat (42893) 2000000,Coeff.rat (959827) 10000000,Coeff.rat (1033) 1250000,Coeff.rat (11197) 200000],![Coeff.rat (2959) 1250000,Coeff.rat (1879) 2000000,Coeff.rat (22681) 5000000,Coeff.rat (15159317) 10000000,Coeff.rat (1621337) 10000000],![Coeff.rat (73269) 10000000,Coeff.rat (18991) 2500000,Coeff.rat (43061) 10000000,Coeff.rat (171781) 400000,Coeff.rat (202969) 2500000]]
  taper := fun _=>false
  eta0 := bySign
    ![![Coeff.rat (469) 5000000,Coeff.rat (369) 625000],![Coeff.rat (1243) 10000000,Coeff.rat (259) 2000000],![Coeff.rat (3771) 2500000,Coeff.rat (3023) 10000000],![Coeff.rat (3361) 10000000,Coeff.rat (4489) 10000000]]
    ![![Coeff.rat (1271) 10000000,Coeff.rat (133) 1000000],![Coeff.rat (221) 78125,Coeff.rat (511) 1250000],![Coeff.rat (10335391) 10000000,Coeff.rat (1007) 10000000],![Coeff.rat (223) 2500000,Coeff.rat (323) 2000000]]
  eta1 := bySign
    ![![Coeff.rat (44998941) 5000000,Coeff.rat (34011059) 5000000],![Coeff.rat (22499293) 2500000,Coeff.rat (44998437) 5000000],![Coeff.rat (3459) 2500000,Coeff.rat (2893) 10000000],![Coeff.rat (44997159) 5000000,Coeff.rat (22498459) 2500000]]
    ![![Coeff.rat (22499333) 2500000,Coeff.rat (89996829) 10000000],![Coeff.rat (2175103) 250000,Coeff.rat (43) 125000],![Coeff.rat (79663227) 10000000,Coeff.rat (89997769) 10000000],![Coeff.rat (1124971) 125000,Coeff.rat (299) 1250000]]
  add1 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  add3 := bySign
    ![0,0,0,0]
    ![0,0,0,0]
  beta := Coeff.rat (156533083) 10000000
  delta := Coeff.rat (43525219) 10000000
  scale := Coeff.rat (12780053) 10000000

def model13_3 := packModel frame13_3 schur13_3 curve13_3 bounds13

theorem squares13_3 : model13_3.Squares :=
  pack_squares good13_3 frame13_3_axes

def models13 : Fin 4 → Model := ![model13_0,model13_1,model13_2,model13_3]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.squares13_0
#print axioms KuramotoCore.Round12.SmallArc.squares13_1
#print axioms KuramotoCore.Round12.SmallArc.squares13_2
#print axioms KuramotoCore.Round12.SmallArc.squares13_3
