import RootMassData0
import RootMassPolynomial

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass0
open RootAlgebraicIntervals

set_option maxHeartbeats 4000000 in
theorem coefficientValues_eq (q : ℝ) (v u i : Fin 4) :
    coefficientValues q v u i=
      linearSlope (fun _ => 0) (beta q v) (gamma q v) (massCoefficients q v)
        (massVertices q u) (lowerVertices q u) (upperVertices q u) i+
          scales q v*massVertices q u i := by
  fin_cases v <;> fin_cases u <;> fin_cases i
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e508 q= -(e122 q*((e34 q-e55 q)/2))+e126 q*e63 q+
      (e130 q*e55 q+(e80 q*e63 q+(e2 q*e63 q+e91 q*e63 q)))+e134 q*e55 q
    dsimp only [e1,e2,e26,e80,e91,e122,e126,e130,e134,e389,e390,e496,e497,e498,e499,e500,e501,e502,e503,e504,e505,e506,e507,e508]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e784 q= -(e123 q*((e34 q-e63 q)/2))+e127 q*e63 q+
      (e82 q*e55 q+(e131 q*e63 q+(e83 q*e63 q+e2 q*e63 q)))+e134 q*e63 q
    dsimp only [e1,e2,e26,e82,e83,e123,e127,e131,e134,e770,e771,e772,e773,e774,e775,e776,e777,e778,e779,e780,e781,e782,e783,e784]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1059 q= -(e124 q*((e34 q-e63 q)/2))+e128 q*e63 q+
      (e2 q*e55 q+(e85 q*e63 q+(e132 q*e63 q+e86 q*e63 q)))+e134 q*e63 q
    dsimp only [e1,e2,e26,e85,e86,e124,e128,e132,e134,e775,e776,e783,e1048,e1049,e1050,e1051,e1052,e1053,e1054,e1055,e1056,e1057,e1058,e1059]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1337 q= -(e125 q*((e34 q-e63 q)/2))+e129 q*e63 q+
      (e89 q*e55 q+(e2 q*e63 q+(e88 q*e63 q+e133 q*e63 q)))+e134 q*e63 q
    dsimp only [e1,e2,e26,e88,e89,e125,e129,e133,e134,e775,e776,e783,e1326,e1327,e1328,e1329,e1330,e1331,e1332,e1333,e1334,e1335,e1336,e1337]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e527 q= -(e122 q*((e34 q-e55 q)/2))+e126 q*e67 q+
      (e130 q*e55 q+(e80 q*e67 q+(e2 q*e55 q+e91 q*e67 q)))+e134 q*e55 q
    dsimp only [e1,e2,e26,e80,e91,e122,e126,e130,e134,e389,e390,e496,e501,e502,e503,e507,e520,e521,e522,e523,e524,e525,e526,e527]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e809 q= -(e123 q*((e34 q-e67 q)/2))+e127 q*e55 q+
      (e82 q*e55 q+(e131 q*e67 q+(e83 q*e55 q+e2 q*e67 q)))+e134 q*e67 q
    dsimp only [e1,e2,e26,e82,e83,e123,e127,e131,e134,e770,e796,e797,e798,e799,e800,e801,e802,e803,e804,e805,e806,e807,e808,e809]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1082 q= -(e124 q*((e34 q-e55 q)/2))+e128 q*e67 q+
      (e2 q*e55 q+(e85 q*e67 q+(e132 q*e55 q+e86 q*e67 q)))+e134 q*e55 q
    dsimp only [e1,e2,e26,e85,e86,e124,e128,e132,e134,e389,e390,e507,e1071,e1072,e1073,e1074,e1075,e1076,e1077,e1078,e1079,e1080,e1081,e1082]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1364 q= -(e125 q*((e34 q-e67 q)/2))+e129 q*e55 q+
      (e89 q*e55 q+(e2 q*e67 q+(e88 q*e55 q+e133 q*e67 q)))+e134 q*e67 q
    dsimp only [e1,e2,e26,e88,e89,e125,e129,e133,e134,e800,e801,e808,e1326,e1354,e1355,e1356,e1357,e1358,e1359,e1360,e1361,e1362,e1363,e1364]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e563 q= -(e122 q*((e34 q-e71 q)/2))+e126 q*e75 q+
      (e130 q*e71 q+(e80 q*e71 q+(e2 q*e71 q+e91 q*e75 q)))+e134 q*e71 q
    dsimp only [e1,e2,e26,e80,e91,e122,e126,e130,e134,e392,e393,e551,e552,e553,e554,e555,e556,e557,e558,e559,e560,e561,e562,e563]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e844 q= -(e123 q*((e34 q-e71 q)/2))+e127 q*e71 q+
      (e82 q*e71 q+(e131 q*e71 q+(e83 q*e71 q+e2 q*e75 q)))+e134 q*e71 q
    dsimp only [e1,e2,e26,e82,e83,e123,e127,e131,e134,e392,e393,e562,e833,e834,e835,e836,e837,e838,e839,e840,e841,e842,e843,e844]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1116 q= -(e124 q*((e34 q-e71 q)/2))+e128 q*e75 q+
      (e2 q*e71 q+(e85 q*e71 q+(e132 q*e71 q+e86 q*e75 q)))+e134 q*e71 q
    dsimp only [e1,e2,e26,e85,e86,e124,e128,e132,e134,e392,e393,e562,e1105,e1106,e1107,e1108,e1109,e1110,e1111,e1112,e1113,e1114,e1115,e1116]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1405 q= -(e125 q*((e34 q-e75 q)/2))+e129 q*e71 q+
      (e89 q*e71 q+(e2 q*e71 q+(e88 q*e71 q+e133 q*e75 q)))+e134 q*e75 q
    dsimp only [e1,e2,e26,e88,e89,e125,e129,e133,e134,e1391,e1392,e1393,e1394,e1395,e1396,e1397,e1398,e1399,e1400,e1401,e1402,e1403,e1404,e1405]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e596 q= -(e122 q*((e34 q-e79 q)/2))+e126 q*e79 q+
      (e130 q*e79 q+(e80 q*e79 q+(e2 q*e79 q+e91 q*e79 q)))+e134 q*e79 q
    dsimp only [e1,e2,e26,e80,e91,e122,e126,e130,e134,e395,e396,e584,e585,e586,e587,e588,e589,e590,e591,e592,e593,e594,e595,e596]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e874 q= -(e123 q*((e34 q-e79 q)/2))+e127 q*e79 q+
      (e82 q*e79 q+(e131 q*e79 q+(e83 q*e79 q+e2 q*e79 q)))+e134 q*e79 q
    dsimp only [e1,e2,e26,e82,e83,e123,e127,e131,e134,e395,e396,e595,e863,e864,e865,e866,e867,e868,e869,e870,e871,e872,e873,e874]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1147 q= -(e124 q*((e34 q-e79 q)/2))+e128 q*e79 q+
      (e2 q*e79 q+(e85 q*e79 q+(e132 q*e79 q+e86 q*e79 q)))+e134 q*e79 q
    dsimp only [e1,e2,e26,e85,e86,e124,e128,e132,e134,e395,e396,e595,e1136,e1137,e1138,e1139,e1140,e1141,e1142,e1143,e1144,e1145,e1146,e1147]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1443 q= -(e125 q*((e34 q-e79 q)/2))+e129 q*e79 q+
      (e89 q*e79 q+(e2 q*e79 q+(e88 q*e79 q+e133 q*e79 q)))+e134 q*e79 q
    dsimp only [e1,e2,e26,e88,e89,e125,e129,e133,e134,e395,e396,e595,e1432,e1433,e1434,e1435,e1436,e1437,e1438,e1439,e1440,e1441,e1442,e1443]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e540 q= -(e179 q*((e34 q-e55 q)/2))+e183 q*e63 q+
      (e187 q*e55 q+(e137 q*e63 q+(e2 q*e63 q+e148 q*e63 q)))+e191 q*e55 q
    dsimp only [e1,e2,e26,e137,e148,e179,e183,e187,e191,e389,e390,e528,e529,e530,e531,e532,e533,e534,e535,e536,e537,e538,e539,e540]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e822 q= -(e180 q*((e34 q-e63 q)/2))+e184 q*e63 q+
      (e139 q*e55 q+(e188 q*e63 q+(e140 q*e63 q+e2 q*e63 q)))+e191 q*e63 q
    dsimp only [e1,e2,e26,e139,e140,e180,e184,e188,e191,e775,e776,e810,e811,e812,e813,e814,e815,e816,e817,e818,e819,e820,e821,e822]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1094 q= -(e181 q*((e34 q-e63 q)/2))+e185 q*e63 q+
      (e2 q*e55 q+(e142 q*e63 q+(e189 q*e63 q+e143 q*e63 q)))+e191 q*e63 q
    dsimp only [e1,e2,e26,e142,e143,e181,e185,e189,e191,e775,e776,e821,e1083,e1084,e1085,e1086,e1087,e1088,e1089,e1090,e1091,e1092,e1093,e1094]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1376 q= -(e182 q*((e34 q-e63 q)/2))+e186 q*e63 q+
      (e146 q*e55 q+(e2 q*e63 q+(e145 q*e63 q+e190 q*e63 q)))+e191 q*e63 q
    dsimp only [e1,e2,e26,e145,e146,e182,e186,e190,e191,e775,e776,e821,e1365,e1366,e1367,e1368,e1369,e1370,e1371,e1372,e1373,e1374,e1375,e1376]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e627 q= -(e179 q*((e34 q-e55 q)/2))+e183 q*e67 q+
      (e187 q*e55 q+(e137 q*e67 q+(e2 q*e55 q+e148 q*e67 q)))+e191 q*e55 q
    dsimp only [e1,e2,e26,e137,e148,e179,e183,e187,e191,e389,e390,e528,e533,e534,e535,e539,e620,e621,e622,e623,e624,e625,e626,e627]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e909 q= -(e180 q*((e34 q-e67 q)/2))+e184 q*e55 q+
      (e139 q*e55 q+(e188 q*e67 q+(e140 q*e55 q+e2 q*e67 q)))+e191 q*e67 q
    dsimp only [e1,e2,e26,e139,e140,e180,e184,e188,e191,e800,e801,e810,e898,e899,e900,e901,e902,e903,e904,e905,e906,e907,e908,e909]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1181 q= -(e181 q*((e34 q-e55 q)/2))+e185 q*e67 q+
      (e2 q*e55 q+(e142 q*e67 q+(e189 q*e55 q+e143 q*e67 q)))+e191 q*e55 q
    dsimp only [e1,e2,e26,e142,e143,e181,e185,e189,e191,e389,e390,e539,e1170,e1171,e1172,e1173,e1174,e1175,e1176,e1177,e1178,e1179,e1180,e1181]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1480 q= -(e182 q*((e34 q-e67 q)/2))+e186 q*e55 q+
      (e146 q*e55 q+(e2 q*e67 q+(e145 q*e55 q+e190 q*e67 q)))+e191 q*e67 q
    dsimp only [e1,e2,e26,e145,e146,e182,e186,e190,e191,e800,e801,e908,e1365,e1470,e1471,e1472,e1473,e1474,e1475,e1476,e1477,e1478,e1479,e1480]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e649 q= -(e179 q*((e34 q-e71 q)/2))+e183 q*e75 q+
      (e187 q*e71 q+(e137 q*e71 q+(e2 q*e71 q+e148 q*e75 q)))+e191 q*e71 q
    dsimp only [e1,e2,e26,e137,e148,e179,e183,e187,e191,e392,e393,e637,e638,e639,e640,e641,e642,e643,e644,e645,e646,e647,e648,e649]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e930 q= -(e180 q*((e34 q-e71 q)/2))+e184 q*e71 q+
      (e139 q*e71 q+(e188 q*e71 q+(e140 q*e71 q+e2 q*e75 q)))+e191 q*e71 q
    dsimp only [e1,e2,e26,e139,e140,e180,e184,e188,e191,e392,e393,e648,e919,e920,e921,e922,e923,e924,e925,e926,e927,e928,e929,e930]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1202 q= -(e181 q*((e34 q-e71 q)/2))+e185 q*e75 q+
      (e2 q*e71 q+(e142 q*e71 q+(e189 q*e71 q+e143 q*e75 q)))+e191 q*e71 q
    dsimp only [e1,e2,e26,e142,e143,e181,e185,e189,e191,e392,e393,e648,e1191,e1192,e1193,e1194,e1195,e1196,e1197,e1198,e1199,e1200,e1201,e1202]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1506 q= -(e182 q*((e34 q-e75 q)/2))+e186 q*e71 q+
      (e146 q*e71 q+(e2 q*e71 q+(e145 q*e71 q+e190 q*e75 q)))+e191 q*e75 q
    dsimp only [e1,e2,e26,e145,e146,e182,e186,e190,e191,e1396,e1397,e1494,e1495,e1496,e1497,e1498,e1499,e1500,e1501,e1502,e1503,e1504,e1505,e1506]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e677 q= -(e179 q*((e34 q-e79 q)/2))+e183 q*e79 q+
      (e187 q*e79 q+(e137 q*e79 q+(e2 q*e79 q+e148 q*e79 q)))+e191 q*e79 q
    dsimp only [e1,e2,e26,e137,e148,e179,e183,e187,e191,e395,e396,e665,e666,e667,e668,e669,e670,e671,e672,e673,e674,e675,e676,e677]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e959 q= -(e180 q*((e34 q-e79 q)/2))+e184 q*e79 q+
      (e139 q*e79 q+(e188 q*e79 q+(e140 q*e79 q+e2 q*e79 q)))+e191 q*e79 q
    dsimp only [e1,e2,e26,e139,e140,e180,e184,e188,e191,e395,e396,e676,e948,e949,e950,e951,e952,e953,e954,e955,e956,e957,e958,e959]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1233 q= -(e181 q*((e34 q-e79 q)/2))+e185 q*e79 q+
      (e2 q*e79 q+(e142 q*e79 q+(e189 q*e79 q+e143 q*e79 q)))+e191 q*e79 q
    dsimp only [e1,e2,e26,e142,e143,e181,e185,e189,e191,e395,e396,e676,e1222,e1223,e1224,e1225,e1226,e1227,e1228,e1229,e1230,e1231,e1232,e1233]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1543 q= -(e182 q*((e34 q-e79 q)/2))+e186 q*e79 q+
      (e146 q*e79 q+(e2 q*e79 q+(e145 q*e79 q+e190 q*e79 q)))+e191 q*e79 q
    dsimp only [e1,e2,e26,e145,e146,e182,e186,e190,e191,e395,e396,e676,e1532,e1533,e1534,e1535,e1536,e1537,e1538,e1539,e1540,e1541,e1542,e1543]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e576 q= -(e308 q*((e34 q-e55 q)/2))+e300 q*e63 q+
      (e326 q*e55 q+(e266 q*e63 q+(e2 q*e63 q+e295 q*e63 q)))+e330 q*e55 q
    dsimp only [e1,e2,e26,e295,e300,e389,e390,e564,e565,e566,e567,e568,e569,e570,e571,e572,e573,e574,e575,e576]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e855 q= -(e313 q*((e34 q-e63 q)/2))+e2 q*e63 q+
      (e268 q*e55 q+(e327 q*e63 q+(e276 q*e63 q+e2 q*e63 q)))+e330 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e845,e846,e847,e848,e849,e850,e851,e852,e853,e854,e855]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1128 q= -(e319 q*((e34 q-e63 q)/2))+e301 q*e63 q+
      (e2 q*e55 q+(e278 q*e63 q+(e328 q*e63 q+e284 q*e63 q)))+e330 q*e63 q
    dsimp only [e1,e2,e26,e284,e301,e775,e776,e854,e1117,e1118,e1119,e1120,e1121,e1122,e1123,e1124,e1125,e1126,e1127,e1128]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1417 q= -(e325 q*((e34 q-e63 q)/2))+e302 q*e63 q+
      (e294 q*e55 q+(e2 q*e63 q+(e285 q*e63 q+e329 q*e63 q)))+e330 q*e63 q
    dsimp only [e1,e2,e26,e285,e294,e302,e325,e329,e775,e776,e854,e1406,e1407,e1408,e1409,e1410,e1411,e1412,e1413,e1414,e1415,e1416,e1417]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e657 q= -(e308 q*((e34 q-e55 q)/2))+e300 q*e67 q+
      (e326 q*e55 q+(e266 q*e67 q+(e2 q*e55 q+e295 q*e67 q)))+e330 q*e55 q
    dsimp only [e1,e2,e26,e295,e300,e389,e390,e564,e569,e570,e571,e575,e650,e651,e652,e653,e654,e655,e656,e657]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e940 q= -(e313 q*((e34 q-e67 q)/2))+e2 q*e55 q+
      (e268 q*e55 q+(e327 q*e67 q+(e276 q*e55 q+e2 q*e67 q)))+e330 q*e67 q
    dsimp only [e1,e2,e26,e800,e801,e845,e931,e932,e933,e934,e935,e936,e937,e938,e939,e940]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1214 q= -(e319 q*((e34 q-e55 q)/2))+e301 q*e67 q+
      (e2 q*e55 q+(e278 q*e67 q+(e328 q*e55 q+e284 q*e67 q)))+e330 q*e55 q
    dsimp only [e1,e2,e26,e284,e301,e389,e390,e575,e1203,e1204,e1205,e1206,e1207,e1208,e1209,e1210,e1211,e1212,e1213,e1214]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1517 q= -(e325 q*((e34 q-e67 q)/2))+e302 q*e55 q+
      (e294 q*e55 q+(e2 q*e67 q+(e285 q*e55 q+e329 q*e67 q)))+e330 q*e67 q
    dsimp only [e1,e2,e26,e285,e294,e302,e325,e329,e800,e801,e939,e1406,e1507,e1508,e1509,e1510,e1511,e1512,e1513,e1514,e1515,e1516,e1517]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e708 q= -(e308 q*((e34 q-e71 q)/2))+e300 q*e75 q+
      (e326 q*e71 q+(e266 q*e71 q+(e2 q*e71 q+e295 q*e75 q)))+e330 q*e71 q
    dsimp only [e1,e2,e26,e295,e300,e392,e393,e696,e697,e698,e699,e700,e701,e702,e703,e704,e705,e706,e707,e708]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e991 q= -(e313 q*((e34 q-e71 q)/2))+e2 q*e71 q+
      (e268 q*e71 q+(e327 q*e71 q+(e276 q*e71 q+e2 q*e75 q)))+e330 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e707,e982,e983,e984,e985,e986,e987,e988,e989,e990,e991]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1267 q= -(e319 q*((e34 q-e71 q)/2))+e301 q*e75 q+
      (e2 q*e71 q+(e278 q*e71 q+(e328 q*e71 q+e284 q*e75 q)))+e330 q*e71 q
    dsimp only [e1,e2,e26,e284,e301,e392,e393,e707,e1256,e1257,e1258,e1259,e1260,e1261,e1262,e1263,e1264,e1265,e1266,e1267]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1581 q= -(e325 q*((e34 q-e75 q)/2))+e302 q*e71 q+
      (e294 q*e71 q+(e2 q*e71 q+(e285 q*e71 q+e329 q*e75 q)))+e330 q*e75 q
    dsimp only [e1,e2,e26,e285,e294,e302,e325,e329,e1396,e1397,e1569,e1570,e1571,e1572,e1573,e1574,e1575,e1576,e1577,e1578,e1579,e1580,e1581]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e727 q= -(e308 q*((e34 q-e79 q)/2))+e300 q*e79 q+
      (e326 q*e79 q+(e266 q*e79 q+(e2 q*e79 q+e295 q*e79 q)))+e330 q*e79 q
    dsimp only [e1,e2,e26,e295,e300,e395,e396,e715,e716,e717,e718,e719,e720,e721,e722,e723,e724,e725,e726,e727]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1007 q= -(e313 q*((e34 q-e79 q)/2))+e2 q*e79 q+
      (e268 q*e79 q+(e327 q*e79 q+(e276 q*e79 q+e2 q*e79 q)))+e330 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e726,e998,e999,e1000,e1001,e1002,e1003,e1004,e1005,e1006,e1007]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1285 q= -(e319 q*((e34 q-e79 q)/2))+e301 q*e79 q+
      (e2 q*e79 q+(e278 q*e79 q+(e328 q*e79 q+e284 q*e79 q)))+e330 q*e79 q
    dsimp only [e1,e2,e26,e284,e301,e395,e396,e726,e1274,e1275,e1276,e1277,e1278,e1279,e1280,e1281,e1282,e1283,e1284,e1285]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1606 q= -(e325 q*((e34 q-e79 q)/2))+e302 q*e79 q+
      (e294 q*e79 q+(e2 q*e79 q+(e285 q*e79 q+e329 q*e79 q)))+e330 q*e79 q
    dsimp only [e1,e2,e26,e285,e294,e302,e325,e329,e395,e396,e726,e1595,e1596,e1597,e1598,e1599,e1600,e1601,e1602,e1603,e1604,e1605,e1606]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e609 q= -(e374 q*((e34 q-e55 q)/2))+e378 q*e63 q+
      (e382 q*e55 q+(e332 q*e63 q+(e2 q*e63 q+e343 q*e63 q)))+e386 q*e55 q
    dsimp only [e1,e2,e26,e332,e343,e374,e378,e382,e386,e389,e390,e597,e598,e599,e600,e601,e602,e603,e604,e605,e606,e607,e608,e609]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e887 q= -(e375 q*((e34 q-e63 q)/2))+e379 q*e63 q+
      (e334 q*e55 q+(e383 q*e63 q+(e335 q*e63 q+e2 q*e63 q)))+e386 q*e63 q
    dsimp only [e1,e2,e26,e334,e335,e375,e379,e383,e386,e775,e776,e875,e876,e877,e878,e879,e880,e881,e882,e883,e884,e885,e886,e887]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1159 q= -(e376 q*((e34 q-e63 q)/2))+e380 q*e63 q+
      (e2 q*e55 q+(e337 q*e63 q+(e384 q*e63 q+e338 q*e63 q)))+e386 q*e63 q
    dsimp only [e1,e2,e26,e337,e338,e376,e380,e384,e386,e775,e776,e886,e1148,e1149,e1150,e1151,e1152,e1153,e1154,e1155,e1156,e1157,e1158,e1159]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1455 q= -(e377 q*((e34 q-e63 q)/2))+e381 q*e63 q+
      (e341 q*e55 q+(e2 q*e63 q+(e340 q*e63 q+e385 q*e63 q)))+e386 q*e63 q
    dsimp only [e1,e2,e26,e340,e341,e377,e381,e385,e386,e775,e776,e886,e1444,e1445,e1446,e1447,e1448,e1449,e1450,e1451,e1452,e1453,e1454,e1455]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e685 q= -(e374 q*((e34 q-e55 q)/2))+e378 q*e67 q+
      (e382 q*e55 q+(e332 q*e67 q+(e2 q*e55 q+e343 q*e67 q)))+e386 q*e55 q
    dsimp only [e1,e2,e26,e332,e343,e374,e378,e382,e386,e389,e390,e597,e602,e603,e604,e608,e678,e679,e680,e681,e682,e683,e684,e685]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e971 q= -(e375 q*((e34 q-e67 q)/2))+e379 q*e55 q+
      (e334 q*e55 q+(e383 q*e67 q+(e335 q*e55 q+e2 q*e67 q)))+e386 q*e67 q
    dsimp only [e1,e2,e26,e334,e335,e375,e379,e383,e386,e800,e801,e875,e960,e961,e962,e963,e964,e965,e966,e967,e968,e969,e970,e971]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1245 q= -(e376 q*((e34 q-e55 q)/2))+e380 q*e67 q+
      (e2 q*e55 q+(e337 q*e67 q+(e384 q*e55 q+e338 q*e67 q)))+e386 q*e55 q
    dsimp only [e1,e2,e26,e337,e338,e376,e380,e384,e386,e389,e390,e608,e1234,e1235,e1236,e1237,e1238,e1239,e1240,e1241,e1242,e1243,e1244,e1245]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1554 q= -(e377 q*((e34 q-e67 q)/2))+e381 q*e55 q+
      (e341 q*e55 q+(e2 q*e67 q+(e340 q*e55 q+e385 q*e67 q)))+e386 q*e67 q
    dsimp only [e1,e2,e26,e340,e341,e377,e381,e385,e386,e800,e801,e970,e1444,e1544,e1545,e1546,e1547,e1548,e1549,e1550,e1551,e1552,e1553,e1554]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e740 q= -(e374 q*((e34 q-e71 q)/2))+e378 q*e75 q+
      (e382 q*e71 q+(e332 q*e71 q+(e2 q*e71 q+e343 q*e75 q)))+e386 q*e71 q
    dsimp only [e1,e2,e26,e332,e343,e374,e378,e382,e386,e392,e393,e728,e729,e730,e731,e732,e733,e734,e735,e736,e737,e738,e739,e740]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1019 q= -(e375 q*((e34 q-e71 q)/2))+e379 q*e71 q+
      (e334 q*e71 q+(e383 q*e71 q+(e335 q*e71 q+e2 q*e75 q)))+e386 q*e71 q
    dsimp only [e1,e2,e26,e334,e335,e375,e379,e383,e386,e392,e393,e739,e1008,e1009,e1010,e1011,e1012,e1013,e1014,e1015,e1016,e1017,e1018,e1019]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1297 q= -(e376 q*((e34 q-e71 q)/2))+e380 q*e75 q+
      (e2 q*e71 q+(e337 q*e71 q+(e384 q*e71 q+e338 q*e75 q)))+e386 q*e71 q
    dsimp only [e1,e2,e26,e337,e338,e376,e380,e384,e386,e392,e393,e739,e1286,e1287,e1288,e1289,e1290,e1291,e1292,e1293,e1294,e1295,e1296,e1297]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1619 q= -(e377 q*((e34 q-e75 q)/2))+e381 q*e71 q+
      (e341 q*e71 q+(e2 q*e71 q+(e340 q*e71 q+e385 q*e75 q)))+e386 q*e75 q
    dsimp only [e1,e2,e26,e340,e341,e377,e381,e385,e386,e1396,e1397,e1607,e1608,e1609,e1610,e1611,e1612,e1613,e1614,e1615,e1616,e1617,e1618,e1619]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e760 q= -(e374 q*((e34 q-e79 q)/2))+e378 q*e79 q+
      (e382 q*e79 q+(e332 q*e79 q+(e2 q*e79 q+e343 q*e79 q)))+e386 q*e79 q
    dsimp only [e1,e2,e26,e332,e343,e374,e378,e382,e386,e395,e396,e748,e749,e750,e751,e752,e753,e754,e755,e756,e757,e758,e759,e760]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1038 q= -(e375 q*((e34 q-e79 q)/2))+e379 q*e79 q+
      (e334 q*e79 q+(e383 q*e79 q+(e335 q*e79 q+e2 q*e79 q)))+e386 q*e79 q
    dsimp only [e1,e2,e26,e334,e335,e375,e379,e383,e386,e395,e396,e759,e1027,e1028,e1029,e1030,e1031,e1032,e1033,e1034,e1035,e1036,e1037,e1038]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1316 q= -(e376 q*((e34 q-e79 q)/2))+e380 q*e79 q+
      (e2 q*e79 q+(e337 q*e79 q+(e384 q*e79 q+e338 q*e79 q)))+e386 q*e79 q
    dsimp only [e1,e2,e26,e337,e338,e376,e380,e384,e386,e395,e396,e759,e1305,e1306,e1307,e1308,e1309,e1310,e1311,e1312,e1313,e1314,e1315,e1316]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1645 q= -(e377 q*((e34 q-e79 q)/2))+e381 q*e79 q+
      (e341 q*e79 q+(e2 q*e79 q+(e340 q*e79 q+e385 q*e79 q)))+e386 q*e79 q
    dsimp only [e1,e2,e26,e340,e341,e377,e381,e385,e386,e395,e396,e759,e1634,e1635,e1636,e1637,e1638,e1639,e1640,e1641,e1642,e1643,e1644,e1645]
    ring

theorem profileCoefficients_eq (q : ℝ) (i : Fin 4) :
    profileCoefficients q i=matrixCoefficients (fun v u => coefficientValues q v u i) := by
  funext m
  fin_cases i <;> fin_cases m
  · rfl
  · change e541 q=e527 q+e540 q
    dsimp only [e1,e2,e541]
  · change e577 q=e563 q+e576 q
    dsimp only [e1,e2,e577]
  · change e610 q=e596 q+e609 q
    dsimp only [e1,e2,e610]
  · rfl
  · change e658 q=e649 q+e657 q
    dsimp only [e1,e2,e658]
  · change e686 q=e677 q+e685 q
    dsimp only [e1,e2,e686]
  · rfl
  · change e741 q=e727 q+e740 q
    dsimp only [e1,e2,e741]
  · rfl
  · rfl
  · change e823 q=e809 q+e822 q
    dsimp only [e1,e2,e823]
  · change e856 q=e844 q+e855 q
    dsimp only [e1,e2,e856]
  · change e888 q=e874 q+e887 q
    dsimp only [e1,e2,e888]
  · rfl
  · change e941 q=e930 q+e940 q
    dsimp only [e1,e2,e941]
  · change e972 q=e959 q+e971 q
    dsimp only [e1,e2,e972]
  · rfl
  · change e1020 q=e1007 q+e1019 q
    dsimp only [e1,e2,e1020]
  · rfl
  · rfl
  · change e1095 q=e1082 q+e1094 q
    dsimp only [e1,e2,e1095]
  · change e1129 q=e1116 q+e1128 q
    dsimp only [e1,e2,e1129]
  · change e1160 q=e1147 q+e1159 q
    dsimp only [e1,e2,e1160]
  · rfl
  · change e1215 q=e1202 q+e1214 q
    dsimp only [e1,e2,e1215]
  · change e1246 q=e1233 q+e1245 q
    dsimp only [e1,e2,e1246]
  · rfl
  · change e1298 q=e1285 q+e1297 q
    dsimp only [e1,e2,e1298]
  · rfl
  · rfl
  · change e1377 q=e1364 q+e1376 q
    dsimp only [e1,e2,e1377]
  · change e1418 q=e1405 q+e1417 q
    dsimp only [e1,e2,e1418]
  · change e1456 q=e1443 q+e1455 q
    dsimp only [e1,e2,e1456]
  · rfl
  · change e1518 q=e1506 q+e1517 q
    dsimp only [e1,e2,e1518]
  · change e1555 q=e1543 q+e1554 q
    dsimp only [e1,e2,e1555]
  · rfl
  · change e1620 q=e1606 q+e1619 q
    dsimp only [e1,e2,e1620]
  · rfl

theorem flowCoefficients_eq (q : ℝ) (e : Fin 4) :
    flowCoefficients q e=fun m =>
      matrixCoefficients (fun v u => massVertices q v (edgeLeft e)*massVertices q u (edgeRight e)) m-
      matrixCoefficients (fun v u => massVertices q v 0*lowerVertices q u 0) m := by
  funext m
  fin_cases e <;> fin_cases m
  · change e400 q=(e55 q*e63 q)-(e55 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e388,e389,e390,e391,e398,e399,e400]
    ring
  · change e405 q=(e55 q*e67 q+e55 q*e63 q)-(e55 q*((e34 q-e55 q)/2)+e55 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e388,e389,e390,e391,e398,e401,e402,e403,e404,e405]
    ring
  · change e413 q=(e55 q*e71 q+e71 q*e63 q)-(e55 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e392,e393,e394,e406,e407,e408,e409,e410,e411,e412,e413]
    ring
  · change e421 q=(e55 q*e79 q+e79 q*e63 q)-(e55 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e395,e396,e397,e414,e415,e416,e417,e418,e419,e420,e421]
    ring
  · change e422 q=(e55 q*e67 q)-(e55 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e398,e399,e401,e422]
    ring
  · change e425 q=(e55 q*e71 q+e71 q*e67 q)-(e55 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e392,e393,e394,e406,e409,e410,e411,e412,e423,e424,e425]
    ring
  · change e428 q=(e55 q*e79 q+e79 q*e67 q)-(e55 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e395,e396,e397,e414,e417,e418,e419,e420,e426,e427,e428]
    ring
  · change e432 q=(e71 q*e71 q)-(e71 q*((e34 q-e71 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e429,e430,e431,e432]
    ring
  · change e440 q=(e71 q*e79 q+e79 q*e71 q)-(e71 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e71 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e395,e396,e397,e433,e434,e435,e436,e437,e438,e439,e440]
    ring
  · change e444 q=(e79 q*e79 q)-(e79 q*((e34 q-e79 q)/2))
    dsimp only [e1,e2,e26,e395,e396,e397,e441,e442,e443,e444]
    ring
  · change e446 q=(e63 q*e63 q)-(e55 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e398,e399,e445,e446]
    ring
  · change e450 q=(e63 q*e55 q+e67 q*e63 q)-(e55 q*((e34 q-e55 q)/2)+e55 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e398,e403,e404,e447,e448,e449,e450]
    ring
  · change e453 q=(e63 q*e71 q+e71 q*e63 q)-(e55 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e392,e393,e394,e407,e409,e410,e411,e412,e451,e452,e453]
    ring
  · change e456 q=(e63 q*e79 q+e79 q*e63 q)-(e55 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e395,e396,e397,e415,e417,e418,e419,e420,e454,e455,e456]
    ring
  · change e458 q=(e67 q*e55 q)-(e55 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e398,e399,e457,e458]
    ring
  · change e462 q=(e67 q*e71 q+e71 q*e55 q)-(e55 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e392,e393,e394,e409,e410,e411,e412,e459,e460,e461,e462]
    ring
  · change e466 q=(e67 q*e79 q+e79 q*e55 q)-(e55 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e395,e396,e397,e417,e418,e419,e420,e463,e464,e465,e466]
    ring
  · change e432 q=(e71 q*e71 q)-(e71 q*((e34 q-e71 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e429,e430,e431,e432]
    ring
  · change e440 q=(e71 q*e79 q+e79 q*e71 q)-(e71 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e71 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e395,e396,e397,e433,e434,e435,e436,e437,e438,e439,e440]
    ring
  · change e444 q=(e79 q*e79 q)-(e79 q*((e34 q-e79 q)/2))
    dsimp only [e1,e2,e26,e395,e396,e397,e441,e442,e443,e444]
    ring
  · change e446 q=(e63 q*e63 q)-(e55 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e398,e399,e445,e446]
    ring
  · change e469 q=(e63 q*e67 q+e55 q*e63 q)-(e55 q*((e34 q-e55 q)/2)+e55 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e388,e389,e390,e391,e398,e403,e404,e467,e468,e469]
    ring
  · change e472 q=(e63 q*e75 q+e71 q*e63 q)-(e55 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e392,e393,e394,e407,e409,e410,e411,e412,e470,e471,e472]
    ring
  · change e456 q=(e63 q*e79 q+e79 q*e63 q)-(e55 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e395,e396,e397,e415,e417,e418,e419,e420,e454,e455,e456]
    ring
  · change e422 q=(e55 q*e67 q)-(e55 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e398,e399,e401,e422]
    ring
  · change e475 q=(e55 q*e75 q+e71 q*e67 q)-(e55 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e392,e393,e394,e409,e410,e411,e412,e423,e473,e474,e475]
    ring
  · change e428 q=(e55 q*e79 q+e79 q*e67 q)-(e55 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e395,e396,e397,e414,e417,e418,e419,e420,e426,e427,e428]
    ring
  · change e477 q=(e71 q*e75 q)-(e71 q*((e34 q-e71 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e430,e431,e476,e477]
    ring
  · change e480 q=(e71 q*e79 q+e79 q*e75 q)-(e71 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e71 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e395,e396,e397,e433,e436,e437,e438,e439,e478,e479,e480]
    ring
  · change e444 q=(e79 q*e79 q)-(e79 q*((e34 q-e79 q)/2))
    dsimp only [e1,e2,e26,e395,e396,e397,e441,e442,e443,e444]
    ring
  · change e481 q=(e63 q*e55 q)-(e55 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e398,e399,e447,e481]
    ring
  · change e483 q=(e63 q*e55 q+e67 q*e55 q)-(e55 q*((e34 q-e55 q)/2)+e55 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e398,e403,e404,e447,e457,e482,e483]
    ring
  · change e486 q=(e63 q*e71 q+e75 q*e55 q)-(e55 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e392,e393,e394,e409,e410,e411,e412,e451,e484,e485,e486]
    ring
  · change e488 q=(e63 q*e79 q+e79 q*e55 q)-(e55 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e395,e396,e397,e417,e418,e419,e420,e454,e464,e487,e488]
    ring
  · change e458 q=(e67 q*e55 q)-(e55 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e398,e399,e457,e458]
    ring
  · change e490 q=(e67 q*e71 q+e75 q*e55 q)-(e55 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e392,e393,e394,e409,e410,e411,e412,e459,e484,e489,e490]
    ring
  · change e466 q=(e67 q*e79 q+e79 q*e55 q)-(e55 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e395,e396,e397,e417,e418,e419,e420,e463,e464,e465,e466]
    ring
  · change e492 q=(e75 q*e71 q)-(e71 q*((e34 q-e71 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e430,e431,e491,e492]
    ring
  · change e495 q=(e75 q*e79 q+e79 q*e71 q)-(e71 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e71 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e395,e396,e397,e434,e436,e437,e438,e439,e493,e494,e495]
    ring
  · change e444 q=(e79 q*e79 q)-(e79 q*((e34 q-e79 q)/2))
    dsimp only [e1,e2,e26,e395,e396,e397,e441,e442,e443,e444]
    ring

end KuramotoCore.QuarterKernel.RootMass0
#print axioms KuramotoCore.QuarterKernel.RootMass0.coefficientValues_eq
#print axioms KuramotoCore.QuarterKernel.RootMass0.profileCoefficients_eq
#print axioms KuramotoCore.QuarterKernel.RootMass0.flowCoefficients_eq
