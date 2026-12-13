/- Round12 replay of the existing negative-parameter Bernstein certificates.
Source: kuramoto-cert/KuramotoCert/Round4CubicPairConstants.lean. This file
contains finite polynomial identities only; physical envelope bridges are separate. -/
import ProjectivePairPolynomial

/-! A1i finite polynomial certificates only; no global synchronization theorem. -/
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000


namespace KuramotoRound4CubicPair
noncomputable section
open KuramotoRound4Pair

def hiC (z : ℝ) : ℝ := 1+z/2-z^2/8+z^3/16

def padj (s ca u v : ℝ) : ℝ :=
  ca*u^2*v^2*lo (u^2)*lo (v^2)+5*u^2*lo (v^2)+5*v^2*lo (u^2)
  -2*(u+v)^2-(u+v)^3-s*(u^3+v^3)*(1-u*v)

def popp (s co u v : ℝ) : ℝ :=
  co*u^2*v^2*lo (u^2)*lo (v^2)+4+3*(u^2+v^2)+2*u^2*v^2
  -s*(u^4+v^4)-u*v*(2+(1+s)*(u^2+v^2))-5*u^2*hiC (v^2)-5*v^2*hiC (u^2)

theorem cubic_upper_square (z : ℝ) :
    (hiC z)^2-(1+z)=z^4*((z-2)^2+16)/256 := by unfold hiC; ring

theorem cubic_radical_enclosure (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    lo z ≤ Real.sqrt (1+z) ∧ Real.sqrt (1+z) ≤ hiC z := by
  have hl := (KuramotoRound4Pair.radical_enclosure z hz hz1).1
  have hzz : z^2 ≤ z := by nlinarith [mul_nonneg hz (by linarith : 0 ≤ 1-z)]
  have hh : 0 ≤ hiC z := by unfold hiC; nlinarith [pow_nonneg hz 3]
  have hs := Real.sq_sqrt (by linarith : 0 ≤ 1+z)
  have hs0 := Real.sqrt_nonneg (1+z)
  have he := cubic_upper_square z
  have hp : 0 ≤ z^4*((z-2)^2+16)/256 := by positivity
  exact ⟨hl, by nlinarith⟩

theorem adjacent_sign_difference (s u v : ℝ) :
    (2*(u+v)^2+(u+v)^3+s*(u^3+v^3)*(1-u*v))
      -(2*(u-v)^2+(u-v)^3+s*(u^3-v^3)*(1+u*v))
      =2*v*(4*u+(3-s)*u^2+s*u^2*(1-u^2)+(1+s)*v^2) := by ring

theorem same_coefficient_identity (s a b : ℝ) :
    3+a*b-s*(a^2+a*b+b^2)+1/2 =
      (3/2)*(1-a^2)+(3/2)*(1-b^2)+(1/2)*(1-a*b)
        +(3/2-s)*(a^2+a*b+b^2) := by ring

theorem opposite_numerator_identity (s a b : ℝ) :
    (1+a*b)*(4+(a+b)^2)+2*(a-b)^2-s*(a^3-b^3)*(a-b) =
      4+3*(a^2+b^2)+2*a^2*b^2-s*(a^4+b^4)
        +a*b*(2+(1+s)*(a^2+b^2)) := by ring

theorem padj_symmetry (s c u v : ℝ) : padj s c u v=padj s c v u := by
  unfold padj lo 
  ring

theorem popp_symmetry (s c u v : ℝ) : popp s c u v=popp s c v u := by
  unfold popp lo hiC
  ring

def g_m1_adj (u t : ℝ) : ℝ :=
  ((7/64))*u^10*t^6 + ((-7/16))*u^8*t^6 + ((-7/16))*u^8*t^4 + ((-7/8))*u^6*t^6 + ((7/4))*u^6*t^4 + ((-7/8))*u^6*t^2 + ((23/8))*u^4*t^4 + ((23/8))*u^4*t^2 + (1)*u^3*t^4 + (1)*u^3*t^1 + (12)*u^2*t^2 + (-2)*u^1*t^3 + (-3)*u^1*t^2 + (-3)*u^1*t^1 + (-2)*u^1*t^0 + (3)*u^0*t^2 + (-4)*u^0*t^1 + (3)*u^0*t^0

theorem m1_adj_triangle_identity (u t : ℝ) :
    padj 1 7 u (u*t)=u^2*g_m1_adj u t := by
  unfold padj lo  g_m1_adj
  ring

def m1_adj_rootL_bernstein (u t : ℝ) : ℝ :=
    3*bb u t 0 10 0 6 +
    14*bb u t 0 10 1 5 +
    28*bb u t 0 10 2 4 +
    32*bb u t 0 10 3 3 +
    23*bb u t 0 10 4 2 +
    10*bb u t 0 10 5 1 +
    2*bb u t 0 10 6 0 +
    29*bb u t 1 9 0 6 +
    (265/2)*bb u t 1 9 1 5 +
    256*bb u t 1 9 2 4 +
    278*bb u t 1 9 3 3 +
    188*bb u t 1 9 4 2 +
    (155/2)*bb u t 1 9 5 1 +
    15*bb u t 1 9 6 0 +
    126*bb u t 2 8 0 6 +
    (1125/2)*bb u t 2 8 1 5 +
    1047*bb u t 2 8 2 4 +
    1074*bb u t 2 8 3 3 +
    675*bb u t 2 8 4 2 +
    (519/2)*bb u t 2 8 5 1 +
    48*bb u t 2 8 6 0 +
    324*bb u t 3 7 0 6 +
    (11281/8)*bb u t 3 7 1 5 +
    (20165/8)*bb u t 3 7 2 4 +
    (9701/4)*bb u t 3 7 3 3 +
    (11147/8)*bb u t 3 7 4 2 +
    (3895/8)*bb u t 3 7 5 1 +
    (337/4)*bb u t 3 7 6 0 +
    546*bb u t 4 6 0 6 +
    (18487/8)*bb u t 4 6 1 5 +
    (505927/128)*bb u t 4 6 2 4 +
    (113199/32)*bb u t 4 6 3 3 +
    (232561/128)*bb u t 4 6 4 2 +
    (35405/64)*bb u t 4 6 5 1 +
    (5511/64)*bb u t 4 6 6 0 +
    630*bb u t 5 5 0 6 +
    (20685/8)*bb u t 5 5 1 5 +
    (269709/64)*bb u t 5 5 2 4 +
    (55593/16)*bb u t 5 5 3 3 +
    (99099/64)*bb u t 5 5 4 2 +
    (12219/32)*bb u t 5 5 5 1 +
    (1581/32)*bb u t 5 5 6 0 +
    504*bb u t 6 4 0 6 +
    (15995/8)*bb u t 6 4 1 5 +
    (1582365/512)*bb u t 6 4 2 4 +
    (297277/128)*bb u t 6 4 3 3 +
    (13839/16)*bb u t 6 4 4 2 +
    (9715/64)*bb u t 6 4 5 1 +
    (905/64)*bb u t 6 4 6 0 +
    276*bb u t 7 3 0 6 +
    (8435/8)*bb u t 7 3 1 5 +
    (196789/128)*bb u t 7 3 2 4 +
    (33341/32)*bb u t 7 3 3 3 +
    (5009/16)*bb u t 7 3 4 2 +
    (547/16)*bb u t 7 3 5 1 +
    (63/16)*bb u t 7 3 6 0 +
    99*bb u t 8 2 0 6 +
    (2901/8)*bb u t 8 2 1 5 +
    (126909/256)*bb u t 8 2 2 4 +
    (19245/64)*bb u t 8 2 3 3 +
    (304793/4096)*bb u t 8 2 4 2 +
    (21593/2048)*bb u t 8 2 5 1 +
    (9497/2048)*bb u t 8 2 6 0 +
    21*bb u t 9 1 0 6 +
    (587/8)*bb u t 9 1 1 5 +
    (11955/128)*bb u t 9 1 2 4 +
    (1627/32)*bb u t 9 1 3 3 +
    (26521/2048)*bb u t 9 1 4 2 +
    (6233/1024)*bb u t 9 1 5 1 +
    (2969/1024)*bb u t 9 1 6 0 +
    2*bb u t 10 0 0 6 +
    (53/8)*bb u t 10 0 1 5 +
    (3989/512)*bb u t 10 0 2 4 +
    (501/128)*bb u t 10 0 3 3 +
    (6457/4096)*bb u t 10 0 4 2 +
    (2969/2048)*bb u t 10 0 5 1 +
    (39719/65536)*bb u t 10 0 6 0

theorem m1_adj_rootL_identity (u t : ℝ) :
    g_m1_adj (0+(1/2)*u) (0+1*t)=m1_adj_rootL_bernstein u t := by
  unfold g_m1_adj m1_adj_rootL_bernstein bb
  ring

theorem m1_adj_rootL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m1_adj (0+(1/2)*u) (0+1*t) := by
  rw [m1_adj_rootL_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m1_adj_rootL_bernstein bb
  positivity

def m1_adj_rootRL_bernstein (u t : ℝ) : ℝ :=
    2*bb u t 0 10 0 6 +
    (149/16)*bb u t 0 10 1 5 +
    (36309/2048)*bb u t 0 10 2 4 +
    (9045/512)*bb u t 0 10 3 3 +
    (640265/65536)*bb u t 0 10 4 2 +
    (94857/32768)*bb u t 0 10 5 1 +
    (1570391/4194304)*bb u t 0 10 6 0 +
    19*bb u t 1 9 0 6 +
    (1385/16)*bb u t 1 9 1 5 +
    (41155/256)*bb u t 1 9 2 4 +
    (9987/64)*bb u t 1 9 3 3 +
    (2768225/32768)*bb u t 1 9 4 2 +
    (410465/16384)*bb u t 1 9 5 1 +
    (3583051/1048576)*bb u t 1 9 6 0 +
    81*bb u t 2 8 0 6 +
    (5763/16)*bb u t 2 8 1 5 +
    (666579/1024)*bb u t 2 8 2 4 +
    (157491/256)*bb u t 2 8 3 3 +
    (21527177/65536)*bb u t 2 8 4 2 +
    (3284873/32768)*bb u t 2 8 5 1 +
    (15907375/1048576)*bb u t 2 8 6 0 +
    204*bb u t 3 7 0 6 +
    (14125/16)*bb u t 3 7 1 5 +
    (792643/512)*bb u t 3 7 2 4 +
    (182387/128)*bb u t 3 7 3 3 +
    (3114191/4096)*bb u t 3 7 4 2 +
    (508655/2048)*bb u t 3 7 5 1 +
    (2852637/65536)*bb u t 3 7 6 0 +
    336*bb u t 4 6 0 6 +
    (22561/16)*bb u t 4 6 1 5 +
    (4896837/2048)*bb u t 4 6 2 4 +
    (1099141/512)*bb u t 4 6 3 3 +
    (2394813/2048)*bb u t 4 6 4 2 +
    (438505/1024)*bb u t 4 6 5 1 +
    (11579851/131072)*bb u t 4 6 6 0 +
    378*bb u t 5 5 0 6 +
    (24507/16)*bb u t 5 5 1 5 +
    (1280361/512)*bb u t 5 5 2 4 +
    (281433/128)*bb u t 5 5 3 3 +
    (323063/256)*bb u t 5 5 4 2 +
    (69149/128)*bb u t 5 5 5 1 +
    (4237829/32768)*bb u t 5 5 6 0 +
    294*bb u t 6 4 0 6 +
    (18305/16)*bb u t 6 4 1 5 +
    (457871/256)*bb u t 6 4 2 4 +
    (99303/64)*bb u t 6 4 3 3 +
    (501489/512)*bb u t 6 4 4 2 +
    (128521/256)*bb u t 6 4 5 1 +
    (4420135/32768)*bb u t 6 4 6 0 +
    156*bb u t 7 3 0 6 +
    (9263/16)*bb u t 7 3 1 5 +
    (13765/16)*bb u t 7 3 2 4 +
    (5971/8)*bb u t 7 3 3 3 +
    (69817/128)*bb u t 7 3 4 2 +
    (21397/64)*bb u t 7 3 5 1 +
    (398121/4096)*bb u t 7 3 6 0 +
    54*bb u t 8 2 0 6 +
    (1515/8)*bb u t 8 2 1 5 +
    (33885/128)*bb u t 8 2 2 4 +
    (7521/32)*bb u t 8 2 3 3 +
    (3353/16)*bb u t 8 2 4 2 +
    (2401/16)*bb u t 8 2 5 1 +
    (750259/16384)*bb u t 8 2 6 0 +
    11*bb u t 9 1 0 6 +
    36*bb u t 9 1 1 5 +
    (1491/32)*bb u t 9 1 2 4 +
    44*bb u t 9 1 3 3 +
    (6401/128)*bb u t 9 1 4 2 +
    (2585/64)*bb u t 9 1 5 1 +
    (51859/4096)*bb u t 9 1 6 0 +
    1*bb u t 10 0 0 6 +
    3*bb u t 10 0 1 5 +
    (7/2)*bb u t 10 0 2 4 +
    (15/4)*bb u t 10 0 3 3 +
    (1427/256)*bb u t 10 0 4 2 +
    (627/128)*bb u t 10 0 5 1 +
    (6371/4096)*bb u t 10 0 6 0

theorem m1_adj_rootRL_identity (u t : ℝ) :
    g_m1_adj ((1/2)+(1/2)*u) (0+(1/2)*t)=m1_adj_rootRL_bernstein u t := by
  unfold g_m1_adj m1_adj_rootRL_bernstein bb
  ring

theorem m1_adj_rootRL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m1_adj ((1/2)+(1/2)*u) (0+(1/2)*t) := by
  rw [m1_adj_rootRL_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m1_adj_rootRL_bernstein bb
  positivity

def m1_adj_rootRR_bernstein (u t : ℝ) : ℝ :=
    (1570391/4194304)*bb u t 0 10 0 6 +
    (1675749/1048576)*bb u t 0 10 1 5 +
    (3445865/1048576)*bb u t 0 10 2 4 +
    (603555/131072)*bb u t 0 10 3 3 +
    (1174137/262144)*bb u t 0 10 4 2 +
    (166661/65536)*bb u t 0 10 5 1 +
    (39719/65536)*bb u t 0 10 6 0 +
    (3583051/1048576)*bb u t 1 9 0 6 +
    (4181713/262144)*bb u t 1 9 1 5 +
    (10217165/262144)*bb u t 1 9 2 4 +
    (2110511/32768)*bb u t 1 9 3 3 +
    (4447317/65536)*bb u t 1 9 4 2 +
    (640929/16384)*bb u t 1 9 5 1 +
    (151091/16384)*bb u t 1 9 6 0 +
    (15907375/1048576)*bb u t 2 8 0 6 +
    (21443141/262144)*bb u t 2 8 1 5 +
    (61929493/262144)*bb u t 2 8 2 4 +
    (14091815/32768)*bb u t 2 8 3 3 +
    (30438073/65536)*bb u t 2 8 4 2 +
    (4351277/16384)*bb u t 2 8 5 1 +
    (1008259/16384)*bb u t 2 8 6 0 +
    (2852637/65536)*bb u t 3 7 0 6 +
    (4488671/16384)*bb u t 3 7 1 5 +
    (14553919/16384)*bb u t 3 7 2 4 +
    (3455557/2048)*bb u t 3 7 3 3 +
    (7468179/4096)*bb u t 3 7 4 2 +
    (1053231/1024)*bb u t 3 7 5 1 +
    (240193/1024)*bb u t 3 7 6 0 +
    (11579851/131072)*bb u t 4 6 0 6 +
    (20707393/32768)*bb u t 4 6 1 5 +
    (71693173/32768)*bb u t 4 6 2 4 +
    (17262335/4096)*bb u t 4 6 3 3 +
    (37026425/8192)*bb u t 4 6 4 2 +
    (5153541/2048)*bb u t 4 6 5 1 +
    (1159887/2048)*bb u t 4 6 6 0 +
    (4237829/32768)*bb u t 5 5 0 6 +
    (8287951/8192)*bb u t 5 5 1 5 +
    (29650091/8192)*bb u t 5 5 2 4 +
    (7148017/1024)*bb u t 5 5 3 3 +
    (15188687/2048)*bb u t 5 5 4 2 +
    (2090275/512)*bb u t 5 5 5 1 +
    (465449/512)*bb u t 5 5 6 0 +
    (4420135/32768)*bb u t 6 4 0 6 +
    (9147733/8192)*bb u t 6 4 1 5 +
    (33199129/8192)*bb u t 6 4 2 4 +
    (7972291/1024)*bb u t 6 4 3 3 +
    (16788321/2048)*bb u t 6 4 4 2 +
    (2288813/512)*bb u t 6 4 5 1 +
    (505199/512)*bb u t 6 4 6 0 +
    (398121/4096)*bb u t 7 3 0 6 +
    (852011/1024)*bb u t 7 3 1 5 +
    (3106831/1024)*bb u t 7 3 2 4 +
    (741845/128)*bb u t 7 3 3 3 +
    (1549799/256)*bb u t 7 3 4 2 +
    (209647/64)*bb u t 7 3 5 1 +
    (45929/64)*bb u t 7 3 6 0 +
    (750259/16384)*bb u t 8 2 0 6 +
    (1636121/4096)*bb u t 8 2 1 5 +
    (5965693/4096)*bb u t 8 2 2 4 +
    (1416047/512)*bb u t 8 2 3 3 +
    (2938021/1024)*bb u t 8 2 4 2 +
    (394817/256)*bb u t 8 2 5 1 +
    (85915/256)*bb u t 8 2 6 0 +
    (51859/4096)*bb u t 9 1 0 6 +
    (114217/1024)*bb u t 9 1 1 5 +
    (415493/1024)*bb u t 9 1 2 4 +
    (98071/128)*bb u t 9 1 3 3 +
    (202277/256)*bb u t 9 1 4 2 +
    (27025/64)*bb u t 9 1 5 1 +
    (5843/64)*bb u t 9 1 6 0 +
    (6371/4096)*bb u t 10 0 0 6 +
    (14097/1024)*bb u t 10 0 1 5 +
    (51113/1024)*bb u t 10 0 2 4 +
    (12003/128)*bb u t 10 0 3 3 +
    (24629/256)*bb u t 10 0 4 2 +
    (3273/64)*bb u t 10 0 5 1 +
    (703/64)*bb u t 10 0 6 0

theorem m1_adj_rootRR_identity (u t : ℝ) :
    g_m1_adj ((1/2)+(1/2)*u) ((1/2)+(1/2)*t)=m1_adj_rootRR_bernstein u t := by
  unfold g_m1_adj m1_adj_rootRR_bernstein bb
  ring

theorem m1_adj_rootRR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m1_adj ((1/2)+(1/2)*u) ((1/2)+(1/2)*t) := by
  rw [m1_adj_rootRR_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m1_adj_rootRR_bernstein bb
  positivity

theorem m1_adj_rootR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m1_adj ((1/2)+(1/2)*u) (0+1*t) := by
  by_cases h : t ≤ 1/2
  · have hp := m1_adj_rootRL_nonneg u (2*t) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring
  · have hp := m1_adj_rootRR_nonneg u (2*t-1) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring

theorem m1_adj_root_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m1_adj (0+1*u) (0+1*t) := by
  by_cases h : u ≤ 1/2
  · have hp := m1_adj_rootL_nonneg (2*u) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring
  · have hp := m1_adj_rootR_nonneg (2*u-1) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring

theorem m1_adj_unit_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m1_adj u t := by simpa using m1_adj_root_nonneg u t hu hu1 ht ht1

theorem m1_adj_triangle_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ padj 1 7 u (u*t) := by
  rw [m1_adj_triangle_identity]
  exact mul_nonneg (sq_nonneg u) (m1_adj_unit_nonneg u t hu hu1 ht ht1)

theorem m1_adj_square_nonneg (u v : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ padj 1 7 u v :=
  square_from_triangle (padj 1 7) (padj_symmetry 1 7)
    m1_adj_triangle_nonneg u v hu hu1 hv hv1

def g_m1_opp (u t : ℝ) : ℝ :=
  ((7/64))*u^12*t^6 + ((-7/16))*u^10*t^6 + ((-7/16))*u^10*t^4 + ((-19/16))*u^8*t^6 + ((7/4))*u^8*t^4 + ((-19/16))*u^8*t^2 + ((33/8))*u^6*t^4 + ((33/8))*u^6*t^2 + (-1)*u^4*t^4 + (-2)*u^4*t^3 + (4)*u^4*t^2 + (-2)*u^4*t^1 + (-1)*u^4*t^0 + (-2)*u^2*t^2 + (-2)*u^2*t^1 + (-2)*u^2*t^0 + (4)*u^0*t^0

theorem m1_opp_triangle_identity (u t : ℝ) :
    popp 1 7 u (u*t)=g_m1_opp u t := by
  unfold popp lo hiC g_m1_opp
  ring

def m1_opp_rootL_bernstein (u t : ℝ) : ℝ :=
    4*bb u t 0 12 0 6 +
    24*bb u t 0 12 1 5 +
    60*bb u t 0 12 2 4 +
    80*bb u t 0 12 3 3 +
    60*bb u t 0 12 4 2 +
    24*bb u t 0 12 5 1 +
    4*bb u t 0 12 6 0 +
    48*bb u t 1 11 0 6 +
    288*bb u t 1 11 1 5 +
    720*bb u t 1 11 2 4 +
    960*bb u t 1 11 3 3 +
    720*bb u t 1 11 4 2 +
    288*bb u t 1 11 5 1 +
    48*bb u t 1 11 6 0 +
    (527/2)*bb u t 2 10 0 6 +
    (3161/2)*bb u t 2 10 1 5 +
    (7899/2)*bb u t 2 10 2 4 +
    5263*bb u t 2 10 3 3 +
    (7889/2)*bb u t 2 10 4 2 +
    (3153/2)*bb u t 2 10 5 1 +
    (525/2)*bb u t 2 10 6 0 +
    875*bb u t 3 9 0 6 +
    5245*bb u t 3 9 1 5 +
    13095*bb u t 3 9 2 4 +
    17430*bb u t 3 9 3 3 +
    13045*bb u t 3 9 4 2 +
    5205*bb u t 3 9 5 1 +
    865*bb u t 3 9 6 0 +
    (31319/16)*bb u t 4 8 0 6 +
    11722*bb u t 4 8 1 5 +
    (467619/16)*bb u t 4 8 2 4 +
    (310667/8)*bb u t 4 8 3 3 +
    (232011/8)*bb u t 4 8 4 2 +
    11542*bb u t 4 8 5 1 +
    (15299/8)*bb u t 4 8 6 0 +
    (6215/2)*bb u t 5 7 0 6 +
    18584*bb u t 5 7 1 5 +
    (92499/2)*bb u t 5 7 2 4 +
    61307*bb u t 5 7 3 3 +
    45651*bb u t 5 7 4 2 +
    18104*bb u t 5 7 5 1 +
    2987*bb u t 5 7 6 0 +
    (14357/4)*bb u t 6 6 0 6 +
    21427*bb u t 6 6 1 5 +
    (27237537/512)*bb u t 6 6 2 4 +
    (8999009/128)*bb u t 6 6 3 3 +
    (26702823/512)*bb u t 6 6 4 2 +
    (5270371/256)*bb u t 6 6 5 1 +
    (864673/256)*bb u t 6 6 6 0 +
    (6077/2)*bb u t 7 5 0 6 +
    18098*bb u t 7 5 1 5 +
    (11469027/256)*bb u t 7 5 2 4 +
    (3775139/64)*bb u t 7 5 3 3 +
    (11149749/256)*bb u t 7 5 4 2 +
    (2187817/128)*bb u t 7 5 5 1 +
    (356323/128)*bb u t 7 5 6 0 +
    (14965/8)*bb u t 8 4 0 6 +
    11110*bb u t 8 4 1 5 +
    (112247141/4096)*bb u t 8 4 2 4 +
    (36782181/1024)*bb u t 8 4 3 3 +
    (54011897/2048)*bb u t 8 4 4 2 +
    (10522415/1024)*bb u t 8 4 5 1 +
    (3395955/2048)*bb u t 8 4 6 0 +
    (1633/2)*bb u t 9 3 0 6 +
    4832*bb u t 9 3 1 5 +
    (12152597/1024)*bb u t 9 3 2 4 +
    (3961365/256)*bb u t 9 3 3 3 +
    (5778401/512)*bb u t 9 3 4 2 +
    (1116087/256)*bb u t 9 3 5 1 +
    (356131/512)*bb u t 9 3 6 0 +
    (959/4)*bb u t 10 2 0 6 +
    (2825/2)*bb u t 10 2 1 5 +
    (7069059/2048)*bb u t 10 2 2 4 +
    (2290307/512)*bb u t 10 2 3 3 +
    (53045513/16384)*bb u t 10 2 4 2 +
    (10143913/8192)*bb u t 10 2 5 1 +
    (1596769/8192)*bb u t 10 2 6 0 +
    (85/2)*bb u t 11 1 0 6 +
    249*bb u t 11 1 1 5 +
    (619385/1024)*bb u t 11 1 2 4 +
    (199289/256)*bb u t 11 1 3 3 +
    (4576233/8192)*bb u t 11 1 4 2 +
    (865481/4096)*bb u t 11 1 5 1 +
    (134193/4096)*bb u t 11 1 6 0 +
    (55/16)*bb u t 12 0 0 6 +
    20*bb u t 12 0 1 5 +
    (197621/4096)*bb u t 12 0 2 4 +
    (63093/1024)*bb u t 12 0 3 3 +
    (717697/16384)*bb u t 12 0 4 2 +
    (134193/8192)*bb u t 12 0 5 1 +
    (655527/262144)*bb u t 12 0 6 0

theorem m1_opp_rootL_identity (u t : ℝ) :
    g_m1_opp (0+(1/2)*u) (0+1*t)=m1_opp_rootL_bernstein u t := by
  unfold g_m1_opp m1_opp_rootL_bernstein bb
  ring

theorem m1_opp_rootL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m1_opp (0+(1/2)*u) (0+1*t) := by
  rw [m1_opp_rootL_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m1_opp_rootL_bernstein bb
  positivity

def m1_opp_rootRL_bernstein (u t : ℝ) : ℝ :=
    (55/16)*bb u t 0 12 0 6 +
    (325/16)*bb u t 0 12 1 5 +
    (818421/16384)*bb u t 0 12 2 4 +
    (267957/4096)*bb u t 0 12 3 3 +
    (12610665/262144)*bb u t 0 12 4 2 +
    (2467625/131072)*bb u t 0 12 5 1 +
    (51376407/16777216)*bb u t 0 12 6 0 +
    40*bb u t 1 11 0 6 +
    (471/2)*bb u t 1 11 1 5 +
    (2363461/4096)*bb u t 1 11 2 4 +
    (770885/1024)*bb u t 1 11 3 3 +
    (72269043/131072)*bb u t 1 11 4 2 +
    (14080627/65536)*bb u t 1 11 5 1 +
    (72945713/2097152)*bb u t 1 11 6 0 +
    (849/4)*bb u t 2 10 0 6 +
    1244*bb u t 2 10 1 5 +
    (24858891/8192)*bb u t 2 10 2 4 +
    (8071819/2048)*bb u t 2 10 3 3 +
    (753197109/262144)*bb u t 2 10 4 2 +
    (146029237/131072)*bb u t 2 10 5 1 +
    (376263529/2097152)*bb u t 2 10 6 0 +
    (1357/2)*bb u t 3 9 0 6 +
    (7909/2)*bb u t 3 9 1 5 +
    (39298853/4096)*bb u t 3 9 2 4 +
    (12692389/1024)*bb u t 3 9 3 3 +
    (588963879/65536)*bb u t 3 9 4 2 +
    (113551079/32768)*bb u t 3 9 5 1 +
    (290881551/524288)*bb u t 3 9 6 0 +
    (11629/8)*bb u t 4 8 0 6 +
    (67303/8)*bb u t 4 8 1 5 +
    (332207557/16384)*bb u t 4 8 2 4 +
    (106603589/4096)*bb u t 4 8 3 3 +
    (1228821209/65536)*bb u t 4 8 4 2 +
    (235424393/32768)*bb u t 4 8 5 1 +
    (1198666817/1048576)*bb u t 4 8 6 0 +
    (4391/2)*bb u t 5 7 0 6 +
    (25187/2)*bb u t 5 7 1 5 +
    (15411903/512)*bb u t 5 7 2 4 +
    (4906735/128)*bb u t 5 7 3 3 +
    (112269879/4096)*bb u t 5 7 4 2 +
    (21357911/2048)*bb u t 5 7 5 1 +
    (108052193/65536)*bb u t 5 7 6 0 +
    (9569/4)*bb u t 6 6 0 6 +
    (54257/4)*bb u t 6 6 1 5 +
    (65698715/2048)*bb u t 6 6 2 4 +
    (20711227/512)*bb u t 6 6 3 3 +
    (117401861/4096)*bb u t 6 6 4 2 +
    (22160045/2048)*bb u t 6 6 5 1 +
    (111441719/65536)*bb u t 6 6 6 0 +
    (3779/2)*bb u t 7 5 0 6 +
    (21101/2)*bb u t 7 5 1 5 +
    (12597975/512)*bb u t 7 5 2 4 +
    (3921031/128)*bb u t 7 5 3 3 +
    (21978363/1024)*bb u t 7 5 4 2 +
    (4113155/512)*bb u t 7 5 5 1 +
    (20592587/16384)*bb u t 7 5 6 0 +
    (17111/16)*bb u t 8 4 0 6 +
    (93557/16)*bb u t 8 4 1 5 +
    (3424537/256)*bb u t 8 4 2 4 +
    16367*bb u t 8 4 3 3 +
    (11573429/1024)*bb u t 8 4 4 2 +
    (2146205/512)*bb u t 8 4 5 1 +
    (42951833/65536)*bb u t 8 4 6 0 +
    (841/2)*bb u t 9 3 0 6 +
    2231*bb u t 9 3 1 5 +
    (317591/64)*bb u t 9 3 2 4 +
    (94693/16)*bb u t 9 3 3 3 +
    (2050269/512)*bb u t 9 3 4 2 +
    (376669/256)*bb u t 9 3 5 1 +
    (1900317/8192)*bb u t 9 3 6 0 +
    108*bb u t 10 2 0 6 +
    (2189/4)*bb u t 10 2 1 5 +
    (148917/128)*bb u t 10 2 2 4 +
    (42553/32)*bb u t 10 2 3 3 +
    (891447/1024)*bb u t 10 2 4 2 +
    (162391/512)*bb u t 10 2 5 1 +
    (422473/8192)*bb u t 10 2 6 0 +
    16*bb u t 11 1 0 6 +
    75*bb u t 11 1 1 5 +
    (4685/32)*bb u t 11 1 2 4 +
    (1225/8)*bb u t 11 1 3 3 +
    (23889/256)*bb u t 11 1 4 2 +
    (4337/128)*bb u t 11 1 5 1 +
    (12491/2048)*bb u t 11 1 6 0 +
    1*bb u t 12 0 0 6 +
    4*bb u t 12 0 1 5 +
    (399/64)*bb u t 12 0 2 4 +
    (75/16)*bb u t 12 0 3 3 +
    (495/256)*bb u t 12 0 4 2 +
    (95/128)*bb u t 12 0 5 1 +
    (975/4096)*bb u t 12 0 6 0

theorem m1_opp_rootRL_identity (u t : ℝ) :
    g_m1_opp ((1/2)+(1/2)*u) (0+(1/2)*t)=m1_opp_rootRL_bernstein u t := by
  unfold g_m1_opp m1_opp_rootRL_bernstein bb
  ring

theorem m1_opp_rootRL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m1_opp ((1/2)+(1/2)*u) (0+(1/2)*t) := by
  rw [m1_opp_rootRL_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m1_opp_rootRL_bernstein bb
  positivity

def m1_opp_rootRR_bernstein (u t : ℝ) : ℝ :=
    (51376407/16777216)*bb u t 0 12 0 6 +
    (75165221/4194304)*bb u t 0 12 1 5 +
    (182776745/4194304)*bb u t 0 12 2 4 +
    (29534179/524288)*bb u t 0 12 3 3 +
    (42786937/1048576)*bb u t 0 12 4 2 +
    (4113669/262144)*bb u t 0 12 5 1 +
    (655527/262144)*bb u t 0 12 6 0 +
    (72945713/2097152)*bb u t 1 11 0 6 +
    (106192123/524288)*bb u t 1 11 1 5 +
    (256811707/524288)*bb u t 1 11 2 4 +
    (41243017/65536)*bb u t 1 11 3 3 +
    (59333479/131072)*bb u t 1 11 4 2 +
    (5658451/32768)*bb u t 1 11 5 1 +
    (893037/32768)*bb u t 1 11 6 0 +
    (376263529/2097152)*bb u t 2 10 0 6 +
    (544673639/524288)*bb u t 2 10 1 5 +
    (1309177673/524288)*bb u t 2 10 2 4 +
    (208828915/65536)*bb u t 2 10 3 3 +
    (298143043/131072)*bb u t 2 10 4 2 +
    (28183899/32768)*bb u t 2 10 5 1 +
    (4401499/32768)*bb u t 2 10 6 0 +
    (290881551/524288)*bb u t 3 9 0 6 +
    (418440337/131072)*bb u t 3 9 1 5 +
    (999107863/131072)*bb u t 3 9 2 4 +
    (158235709/16384)*bb u t 3 9 3 3 +
    (224155629/32768)*bb u t 3 9 4 2 +
    (21004805/8192)*bb u t 3 9 5 1 +
    (3246349/8192)*bb u t 3 9 6 0 +
    (1198666817/1048576)*bb u t 4 8 0 6 +
    (1712605307/262144)*bb u t 4 8 1 5 +
    (4061335651/262144)*bb u t 4 8 2 4 +
    (638814489/32768)*bb u t 4 8 3 3 +
    (898694075/65536)*bb u t 4 8 4 2 +
    (83615815/16384)*bb u t 4 8 5 1 +
    (12819849/16384)*bb u t 4 8 6 0 +
    (108052193/65536)*bb u t 5 7 0 6 +
    (153293291/16384)*bb u t 5 7 1 5 +
    (361229531/16384)*bb u t 5 7 2 4 +
    (56516281/2048)*bb u t 5 7 3 3 +
    (79196335/4096)*bb u t 5 7 4 2 +
    (7352091/1024)*bb u t 5 7 5 1 +
    (1126021/1024)*bb u t 5 7 6 0 +
    (111441719/65536)*bb u t 6 6 0 6 +
    (157044797/16384)*bb u t 6 6 1 5 +
    (368429629/16384)*bb u t 6 6 2 4 +
    (57569331/2048)*bb u t 6 6 3 3 +
    (80921783/4096)*bb u t 6 6 4 2 +
    (7576435/1024)*bb u t 6 6 5 1 +
    (1176321/1024)*bb u t 6 6 6 0 +
    (20592587/16384)*bb u t 7 5 0 6 +
    (28872521/4096)*bb u t 7 5 1 5 +
    (67749857/4096)*bb u t 7 5 2 4 +
    (10666063/512)*bb u t 7 5 3 3 +
    (15251179/1024)*bb u t 7 5 4 2 +
    (1468743/256)*bb u t 7 5 5 1 +
    (236869/256)*bb u t 7 5 6 0 +
    (42951833/65536)*bb u t 8 4 0 6 +
    (60176939/16384)*bb u t 8 4 1 5 +
    (142666759/16384)*bb u t 8 4 2 4 +
    (23021613/2048)*bb u t 8 4 3 3 +
    (34312679/4096)*bb u t 8 4 4 2 +
    (3499675/1024)*bb u t 8 4 5 1 +
    (603513/1024)*bb u t 8 4 6 0 +
    (1900317/8192)*bb u t 9 3 0 6 +
    (2687599/2048)*bb u t 9 3 1 5 +
    (6572311/2048)*bb u t 9 3 2 4 +
    (1120813/256)*bb u t 9 3 3 3 +
    (1803843/512)*bb u t 9 3 4 2 +
    (200975/128)*bb u t 9 3 5 1 +
    (37753/128)*bb u t 9 3 6 0 +
    (422473/8192)*bb u t 10 2 0 6 +
    (617855/2048)*bb u t 10 2 1 5 +
    (1624349/2048)*bb u t 10 2 2 4 +
    (307015/256)*bb u t 10 2 3 3 +
    (553759/512)*bb u t 10 2 4 2 +
    (68463/128)*bb u t 10 2 5 1 +
    (13939/128)*bb u t 10 2 6 0 +
    (12491/2048)*bb u t 11 1 0 6 +
    (20125/512)*bb u t 11 1 1 5 +
    (61663/512)*bb u t 11 1 2 4 +
    (13693/64)*bb u t 11 1 3 3 +
    (28213/128)*bb u t 11 1 4 2 +
    (3829/32)*bb u t 11 1 5 1 +
    (825/32)*bb u t 11 1 6 0 +
    (975/4096)*bb u t 12 0 0 6 +
    (2165/1024)*bb u t 12 0 1 5 +
    (9005/1024)*bb u t 12 0 2 4 +
    (2455/128)*bb u t 12 0 3 3 +
    (5701/256)*bb u t 12 0 4 2 +
    (825/64)*bb u t 12 0 5 1 +
    (183/64)*bb u t 12 0 6 0

theorem m1_opp_rootRR_identity (u t : ℝ) :
    g_m1_opp ((1/2)+(1/2)*u) ((1/2)+(1/2)*t)=m1_opp_rootRR_bernstein u t := by
  unfold g_m1_opp m1_opp_rootRR_bernstein bb
  ring

theorem m1_opp_rootRR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m1_opp ((1/2)+(1/2)*u) ((1/2)+(1/2)*t) := by
  rw [m1_opp_rootRR_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m1_opp_rootRR_bernstein bb
  positivity

theorem m1_opp_rootR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m1_opp ((1/2)+(1/2)*u) (0+1*t) := by
  by_cases h : t ≤ 1/2
  · have hp := m1_opp_rootRL_nonneg u (2*t) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring
  · have hp := m1_opp_rootRR_nonneg u (2*t-1) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring

theorem m1_opp_root_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m1_opp (0+1*u) (0+1*t) := by
  by_cases h : u ≤ 1/2
  · have hp := m1_opp_rootL_nonneg (2*u) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring
  · have hp := m1_opp_rootR_nonneg (2*u-1) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring

theorem m1_opp_unit_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m1_opp u t := by simpa using m1_opp_root_nonneg u t hu hu1 ht ht1

theorem m1_opp_triangle_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ popp 1 7 u (u*t) := by
  rw [m1_opp_triangle_identity]
  exact m1_opp_unit_nonneg u t hu hu1 ht ht1

theorem m1_opp_square_nonneg (u v : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ popp 1 7 u v :=
  square_from_triangle (popp 1 7) (popp_symmetry 1 7)
    m1_opp_triangle_nonneg u v hu hu1 hv hv1

def g_mh_adj (u t : ℝ) : ℝ :=
  ((5/64))*u^10*t^6 + ((-5/16))*u^8*t^6 + ((-5/16))*u^8*t^4 + ((-5/8))*u^6*t^6 + ((5/4))*u^6*t^4 + ((-5/8))*u^6*t^2 + ((15/8))*u^4*t^4 + ((15/8))*u^4*t^2 + ((1/2))*u^3*t^4 + ((1/2))*u^3*t^1 + (10)*u^2*t^2 + ((-3/2))*u^1*t^3 + (-3)*u^1*t^2 + (-3)*u^1*t^1 + ((-3/2))*u^1*t^0 + (3)*u^0*t^2 + (-4)*u^0*t^1 + (3)*u^0*t^0

theorem mh_adj_triangle_identity (u t : ℝ) :
    padj (1/2) 5 u (u*t)=u^2*g_mh_adj u t := by
  unfold padj lo  g_mh_adj
  ring

def mh_adj_rootL_bernstein (u t : ℝ) : ℝ :=
    3*bb u t 0 10 0 6 +
    14*bb u t 0 10 1 5 +
    28*bb u t 0 10 2 4 +
    32*bb u t 0 10 3 3 +
    23*bb u t 0 10 4 2 +
    10*bb u t 0 10 5 1 +
    2*bb u t 0 10 6 0 +
    (117/4)*bb u t 1 9 0 6 +
    134*bb u t 1 9 1 5 +
    (1039/4)*bb u t 1 9 2 4 +
    (1133/4)*bb u t 1 9 3 3 +
    (385/2)*bb u t 1 9 4 2 +
    (319/4)*bb u t 1 9 5 1 +
    (31/2)*bb u t 1 9 6 0 +
    (513/4)*bb u t 2 8 0 6 +
    576*bb u t 2 8 1 5 +
    (4321/4)*bb u t 2 8 2 4 +
    (4477/4)*bb u t 2 8 3 3 +
    (1425/2)*bb u t 2 8 4 2 +
    (1111/4)*bb u t 2 8 5 1 +
    52*bb u t 2 8 6 0 +
    333*bb u t 3 7 0 6 +
    (23425/16)*bb u t 3 7 1 5 +
    (42421/16)*bb u t 3 7 2 4 +
    (20781/8)*bb u t 3 7 3 3 +
    (24491/16)*bb u t 3 7 4 2 +
    (8823/16)*bb u t 3 7 5 1 +
    (785/8)*bb u t 3 7 6 0 +
    567*bb u t 4 6 0 6 +
    (38983/16)*bb u t 4 6 1 5 +
    (544167/128)*bb u t 4 6 2 4 +
    (125371/32)*bb u t 4 6 3 3 +
    (269521/128)*bb u t 4 6 4 2 +
    (43697/64)*bb u t 4 6 5 1 +
    (7239/64)*bb u t 4 6 6 0 +
    (1323/2)*bb u t 5 5 0 6 +
    (44373/16)*bb u t 5 5 1 5 +
    (297713/64)*bb u t 5 5 2 4 +
    (64151/16)*bb u t 5 5 3 3 +
    (123543/64)*bb u t 5 5 4 2 +
    (17341/32)*bb u t 5 5 5 1 +
    (2593/32)*bb u t 5 5 6 0 +
    (1071/2)*bb u t 6 4 0 6 +
    (34979/16)*bb u t 6 4 1 5 +
    (1800287/512)*bb u t 6 4 2 4 +
    (360751/128)*bb u t 6 4 3 3 +
    (76245/64)*bb u t 6 4 4 2 +
    (17559/64)*bb u t 6 4 5 1 +
    (2297/64)*bb u t 6 4 6 0 +
    297*bb u t 7 3 0 6 +
    (18851/16)*bb u t 7 3 1 5 +
    (231967/128)*bb u t 7 3 2 4 +
    (43011/32)*bb u t 7 3 3 3 +
    (7845/16)*bb u t 7 3 4 2 +
    (707/8)*bb u t 7 3 5 1 +
    (177/16)*bb u t 7 3 6 0 +
    108*bb u t 8 2 0 6 +
    (6645/16)*bb u t 8 2 1 5 +
    (155971/256)*bb u t 8 2 2 4 +
    (26683/64)*bb u t 8 2 3 3 +
    (538651/4096)*bb u t 8 2 4 2 +
    (42459/2048)*bb u t 8 2 5 1 +
    (8475/2048)*bb u t 8 2 6 0 +
    (93/4)*bb u t 9 1 0 6 +
    (1383/16)*bb u t 9 1 1 5 +
    (15437/128)*bb u t 9 1 2 4 +
    (2441/32)*bb u t 9 1 3 3 +
    (45211/2048)*bb u t 9 1 4 2 +
    (5147/1024)*bb u t 9 1 5 1 +
    (1819/1024)*bb u t 9 1 6 0 +
    (9/4)*bb u t 10 0 0 6 +
    (129/16)*bb u t 10 0 1 5 +
    (5463/512)*bb u t 10 0 2 4 +
    (807/128)*bb u t 10 0 3 3 +
    (8059/4096)*bb u t 10 0 4 2 +
    (1819/2048)*bb u t 10 0 5 1 +
    (23397/65536)*bb u t 10 0 6 0

theorem mh_adj_rootL_identity (u t : ℝ) :
    g_mh_adj (0+(1/2)*u) (0+1*t)=mh_adj_rootL_bernstein u t := by
  unfold g_mh_adj mh_adj_rootL_bernstein bb
  ring

theorem mh_adj_rootL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_mh_adj (0+(1/2)*u) (0+1*t) := by
  rw [mh_adj_rootL_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold mh_adj_rootL_bernstein bb
  positivity

def mh_adj_rootR_bernstein (u t : ℝ) : ℝ :=
    (9/4)*bb u t 0 10 0 6 +
    (129/16)*bb u t 0 10 1 5 +
    (5463/512)*bb u t 0 10 2 4 +
    (807/128)*bb u t 0 10 3 3 +
    (8059/4096)*bb u t 0 10 4 2 +
    (1819/2048)*bb u t 0 10 5 1 +
    (23397/65536)*bb u t 0 10 6 0 +
    (87/4)*bb u t 1 9 0 6 +
    (1197/16)*bb u t 1 9 1 5 +
    (5939/64)*bb u t 1 9 2 4 +
    (797/16)*bb u t 1 9 3 3 +
    (35379/2048)*bb u t 1 9 4 2 +
    (13043/1024)*bb u t 1 9 5 1 +
    (87881/16384)*bb u t 1 9 6 0 +
    (189/2)*bb u t 2 8 0 6 +
    (4971/16)*bb u t 2 8 1 5 +
    (91909/256)*bb u t 2 8 2 4 +
    (11437/64)*bb u t 2 8 3 3 +
    (361675/4096)*bb u t 2 8 4 2 +
    (184587/2048)*bb u t 2 8 5 1 +
    (596793/16384)*bb u t 2 8 6 0 +
    243*bb u t 3 7 0 6 +
    (12157/16)*bb u t 3 7 1 5 +
    (103993/128)*bb u t 3 7 2 4 +
    (12629/32)*bb u t 3 7 3 3 +
    (82873/256)*bb u t 3 7 4 2 +
    (47641/128)*bb u t 3 7 5 1 +
    (145491/1024)*bb u t 3 7 6 0 +
    (819/2)*bb u t 4 6 0 6 +
    (19369/16)*bb u t 4 6 1 5 +
    (608663/512)*bb u t 4 6 2 4 +
    (79239/128)*bb u t 4 6 3 3 +
    (212923/256)*bb u t 4 6 4 2 +
    (123605/128)*bb u t 4 6 5 1 +
    (717469/2048)*bb u t 4 6 6 0 +
    (945/2)*bb u t 5 5 0 6 +
    (20979/16)*bb u t 5 5 1 5 +
    (150127/128)*bb u t 5 5 2 4 +
    (23875/32)*bb u t 5 5 3 3 +
    (93175/64)*bb u t 5 5 4 2 +
    (52607/32)*bb u t 5 5 5 1 +
    (292907/512)*bb u t 5 5 6 0 +
    378*bb u t 6 4 0 6 +
    (15617/16)*bb u t 6 4 1 5 +
    (25227/32)*bb u t 6 4 2 4 +
    (2803/4)*bb u t 6 4 3 3 +
    (109827/64)*bb u t 6 4 4 2 +
    (59869/32)*bb u t 6 4 5 1 +
    (322253/512)*bb u t 6 4 6 0 +
    207*bb u t 7 3 0 6 +
    (7871/16)*bb u t 7 3 1 5 +
    (5689/16)*bb u t 7 3 2 4 +
    (3919/8)*bb u t 7 3 3 3 +
    (21435/16)*bb u t 7 3 4 2 +
    (22629/16)*bb u t 7 3 5 1 +
    (29603/64)*bb u t 7 3 6 0 +
    (297/4)*bb u t 8 2 0 6 +
    (1281/8)*bb u t 8 2 1 5 +
    (3287/32)*bb u t 8 2 2 4 +
    (1871/8)*bb u t 8 2 3 3 +
    (10633/16)*bb u t 8 2 4 2 +
    (2733/4)*bb u t 8 2 5 1 +
    (55809/256)*bb u t 8 2 6 0 +
    (63/4)*bb u t 9 1 0 6 +
    (121/4)*bb u t 9 1 1 5 +
    (137/8)*bb u t 9 1 2 4 +
    (267/4)*bb u t 9 1 3 3 +
    (1519/8)*bb u t 9 1 4 2 +
    (765/4)*bb u t 9 1 5 1 +
    (3817/64)*bb u t 9 1 6 0 +
    (3/2)*bb u t 10 0 0 6 +
    (5/2)*bb u t 10 0 1 5 +
    (5/4)*bb u t 10 0 2 4 +
    (17/2)*bb u t 10 0 3 3 +
    (381/16)*bb u t 10 0 4 2 +
    (189/8)*bb u t 10 0 5 1 +
    (461/64)*bb u t 10 0 6 0

theorem mh_adj_rootR_identity (u t : ℝ) :
    g_mh_adj ((1/2)+(1/2)*u) (0+1*t)=mh_adj_rootR_bernstein u t := by
  unfold g_mh_adj mh_adj_rootR_bernstein bb
  ring

theorem mh_adj_rootR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_mh_adj ((1/2)+(1/2)*u) (0+1*t) := by
  rw [mh_adj_rootR_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold mh_adj_rootR_bernstein bb
  positivity

theorem mh_adj_root_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_mh_adj (0+1*u) (0+1*t) := by
  by_cases h : u ≤ 1/2
  · have hp := mh_adj_rootL_nonneg (2*u) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring
  · have hp := mh_adj_rootR_nonneg (2*u-1) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring

theorem mh_adj_unit_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_mh_adj u t := by simpa using mh_adj_root_nonneg u t hu hu1 ht ht1

theorem mh_adj_triangle_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ padj (1/2) 5 u (u*t) := by
  rw [mh_adj_triangle_identity]
  exact mul_nonneg (sq_nonneg u) (mh_adj_unit_nonneg u t hu hu1 ht ht1)

theorem mh_adj_square_nonneg (u v : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ padj (1/2) 5 u v :=
  square_from_triangle (padj (1/2) 5) (padj_symmetry (1/2) 5)
    mh_adj_triangle_nonneg u v hu hu1 hv hv1

def g_mh_opp (u t : ℝ) : ℝ :=
  ((5/64))*u^12*t^6 + ((-5/16))*u^10*t^6 + ((-5/16))*u^10*t^4 + ((-15/16))*u^8*t^6 + ((5/4))*u^8*t^4 + ((-15/16))*u^8*t^2 + ((25/8))*u^6*t^4 + ((25/8))*u^6*t^2 + ((-1/2))*u^4*t^4 + ((-3/2))*u^4*t^3 + (2)*u^4*t^2 + ((-3/2))*u^4*t^1 + ((-1/2))*u^4*t^0 + (-2)*u^2*t^2 + (-2)*u^2*t^1 + (-2)*u^2*t^0 + (4)*u^0*t^0

theorem mh_opp_triangle_identity (u t : ℝ) :
    popp (1/2) 5 u (u*t)=g_mh_opp u t := by
  unfold popp lo hiC g_mh_opp
  ring

def mh_opp_rootL_bernstein (u t : ℝ) : ℝ :=
    4*bb u t 0 12 0 6 +
    24*bb u t 0 12 1 5 +
    60*bb u t 0 12 2 4 +
    80*bb u t 0 12 3 3 +
    60*bb u t 0 12 4 2 +
    24*bb u t 0 12 5 1 +
    4*bb u t 0 12 6 0 +
    48*bb u t 1 11 0 6 +
    288*bb u t 1 11 1 5 +
    720*bb u t 1 11 2 4 +
    960*bb u t 1 11 3 3 +
    720*bb u t 1 11 4 2 +
    288*bb u t 1 11 5 1 +
    48*bb u t 1 11 6 0 +
    (527/2)*bb u t 2 10 0 6 +
    (3161/2)*bb u t 2 10 1 5 +
    (7899/2)*bb u t 2 10 2 4 +
    5263*bb u t 2 10 3 3 +
    (7889/2)*bb u t 2 10 4 2 +
    (3153/2)*bb u t 2 10 5 1 +
    (525/2)*bb u t 2 10 6 0 +
    875*bb u t 3 9 0 6 +
    5245*bb u t 3 9 1 5 +
    13095*bb u t 3 9 2 4 +
    17430*bb u t 3 9 3 3 +
    13045*bb u t 3 9 4 2 +
    5205*bb u t 3 9 5 1 +
    865*bb u t 3 9 6 0 +
    (62639/32)*bb u t 4 8 0 6 +
    (375111/32)*bb u t 4 8 1 5 +
    (467627/16)*bb u t 4 8 2 4 +
    (1242683/32)*bb u t 4 8 3 3 +
    (928049/32)*bb u t 4 8 4 2 +
    11542*bb u t 4 8 5 1 +
    (15299/8)*bb u t 4 8 6 0 +
    (12431/4)*bb u t 5 7 0 6 +
    (74343/4)*bb u t 5 7 1 5 +
    (92507/2)*bb u t 5 7 2 4 +
    (245243/4)*bb u t 5 7 3 3 +
    (182609/4)*bb u t 5 7 4 2 +
    18104*bb u t 5 7 5 1 +
    2987*bb u t 5 7 6 0 +
    (28721/8)*bb u t 6 6 0 6 +
    (171465/8)*bb u t 6 6 1 5 +
    (27244697/512)*bb u t 6 6 2 4 +
    (9000681/128)*bb u t 6 6 3 3 +
    (26705007/512)*bb u t 6 6 4 2 +
    (5270347/256)*bb u t 6 6 5 1 +
    (864665/256)*bb u t 6 6 6 0 +
    (12161/4)*bb u t 7 5 0 6 +
    (72441/4)*bb u t 7 5 1 5 +
    (11476171/256)*bb u t 7 5 2 4 +
    (3776795/64)*bb u t 7 5 3 3 +
    (11151821/256)*bb u t 7 5 4 2 +
    (2187745/128)*bb u t 7 5 5 1 +
    (356299/128)*bb u t 7 5 6 0 +
    (29965/16)*bb u t 8 4 0 6 +
    (178005/16)*bb u t 8 4 1 5 +
    (112389545/4096)*bb u t 8 4 2 4 +
    (36814825/1024)*bb u t 8 4 3 3 +
    (54030945/2048)*bb u t 8 4 4 2 +
    (10520975/1024)*bb u t 8 4 5 1 +
    (3394995/2048)*bb u t 8 4 6 0 +
    (3273/4)*bb u t 9 3 0 6 +
    (19377/4)*bb u t 9 3 1 5 +
    (12180953/1024)*bb u t 9 3 2 4 +
    (3967769/256)*bb u t 9 3 3 3 +
    (5781769/512)*bb u t 9 3 4 2 +
    (1115607/256)*bb u t 9 3 5 1 +
    (355811/512)*bb u t 9 3 6 0 +
    (1925/8)*bb u t 10 2 0 6 +
    (11349/8)*bb u t 10 2 1 5 +
    (7097263/2048)*bb u t 10 2 2 4 +
    (2296559/512)*bb u t 10 2 3 3 +
    (53090699/16384)*bb u t 10 2 4 2 +
    (10132395/8192)*bb u t 10 2 5 1 +
    (1592931/8192)*bb u t 10 2 6 0 +
    (171/4)*bb u t 11 1 0 6 +
    (1003/4)*bb u t 11 1 1 5 +
    (623389/1024)*bb u t 11 1 2 4 +
    (200157/256)*bb u t 11 1 3 3 +
    (4581227/8192)*bb u t 11 1 4 2 +
    (863179/4096)*bb u t 11 1 5 1 +
    (133427/4096)*bb u t 11 1 6 0 +
    (111/32)*bb u t 12 0 0 6 +
    (647/32)*bb u t 12 0 1 5 +
    (199609/4096)*bb u t 12 0 2 4 +
    (63513/1024)*bb u t 12 0 3 3 +
    (718531/16384)*bb u t 12 0 4 2 +
    (133427/8192)*bb u t 12 0 5 1 +
    (647397/262144)*bb u t 12 0 6 0

theorem mh_opp_rootL_identity (u t : ℝ) :
    g_mh_opp (0+(1/2)*u) (0+1*t)=mh_opp_rootL_bernstein u t := by
  unfold g_mh_opp mh_opp_rootL_bernstein bb
  ring

theorem mh_opp_rootL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_mh_opp (0+(1/2)*u) (0+1*t) := by
  rw [mh_opp_rootL_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold mh_opp_rootL_bernstein bb
  positivity

def mh_opp_rootRL_bernstein (u t : ℝ) : ℝ :=
    (111/32)*bb u t 0 12 0 6 +
    (1313/64)*bb u t 0 12 1 5 +
    (826809/16384)*bb u t 0 12 2 4 +
    (270601/4096)*bb u t 0 12 3 3 +
    (12722891/262144)*bb u t 0 12 4 2 +
    (2485899/131072)*bb u t 0 12 5 1 +
    (51657397/16777216)*bb u t 0 12 6 0 +
    (81/2)*bb u t 1 11 0 6 +
    (955/4)*bb u t 1 11 1 5 +
    (2396985/4096)*bb u t 1 11 2 4 +
    (781433/1024)*bb u t 1 11 3 3 +
    (73161161/131072)*bb u t 1 11 4 2 +
    (14224713/65536)*bb u t 1 11 5 1 +
    (73488483/2097152)*bb u t 1 11 6 0 +
    (1727/8)*bb u t 2 10 0 6 +
    (20281/16)*bb u t 2 10 1 5 +
    (25344535/8192)*bb u t 2 10 2 4 +
    (8224311/2048)*bb u t 2 10 3 3 +
    (766040367/262144)*bb u t 2 10 4 2 +
    (148084143/131072)*bb u t 2 10 5 1 +
    (380041515/2097152)*bb u t 2 10 6 0 +
    (2777/4)*bb u t 3 9 0 6 +
    (32455/8)*bb u t 3 9 1 5 +
    (40352777/4096)*bb u t 3 9 2 4 +
    (13022569/1024)*bb u t 3 9 3 3 +
    (602802469/65536)*bb u t 3 9 4 2 +
    (115741413/32768)*bb u t 3 9 5 1 +
    (294793709/524288)*bb u t 3 9 6 0 +
    (23989/16)*bb u t 4 8 0 6 +
    (278715/32)*bb u t 4 8 1 5 +
    (344422409/16384)*bb u t 4 8 2 4 +
    (110420713/4096)*bb u t 4 8 3 3 +
    (1268605467/65536)*bb u t 4 8 4 2 +
    (241643659/32768)*bb u t 4 8 5 1 +
    (1220124219/1048576)*bb u t 4 8 6 0 +
    (9155/4)*bb u t 5 7 0 6 +
    (105597/8)*bb u t 5 7 1 5 +
    (16190021/512)*bb u t 5 7 2 4 +
    (5149225/128)*bb u t 5 7 3 3 +
    (117294835/4096)*bb u t 5 7 4 2 +
    (22132371/2048)*bb u t 5 7 5 1 +
    (110614363/65536)*bb u t 5 7 6 0 +
    (20237/8)*bb u t 6 6 0 6 +
    (231315/16)*bb u t 6 6 1 5 +
    (70277771/2048)*bb u t 6 6 2 4 +
    (22133955/512)*bb u t 6 6 3 3 +
    (62362255/2048)*bb u t 6 6 4 2 +
    (11635283/1024)*bb u t 6 6 5 1 +
    (114933181/65536)*bb u t 6 6 6 0 +
    (8147/4)*bb u t 7 5 0 6 +
    (92061/8)*bb u t 7 5 1 5 +
    (13823255/512)*bb u t 7 5 2 4 +
    (4300507/128)*bb u t 7 5 3 3 +
    (2989703/128)*bb u t 7 5 4 2 +
    (275121/32)*bb u t 7 5 5 1 +
    (21445705/16384)*bb u t 7 5 6 0 +
    (37871/32)*bb u t 8 4 0 6 +
    (421665/64)*bb u t 8 4 1 5 +
    (3898247/256)*bb u t 8 4 2 4 +
    (4774801/256)*bb u t 8 4 3 3 +
    (6528183/512)*bb u t 8 4 4 2 +
    (295319/64)*bb u t 8 4 5 1 +
    (45319563/65536)*bb u t 8 4 6 0 +
    (1931/4)*bb u t 9 3 0 6 +
    (21085/8)*bb u t 9 3 1 5 +
    (382139/64)*bb u t 9 3 2 4 +
    (229091/32)*bb u t 9 3 3 3 +
    (2449679/512)*bb u t 9 3 4 2 +
    (433623/256)*bb u t 9 3 5 1 +
    (2041943/8192)*bb u t 9 3 6 0 +
    (523/4)*bb u t 10 2 0 6 +
    (5561/8)*bb u t 10 2 1 5 +
    (196021/128)*bb u t 10 2 2 4 +
    (14247/8)*bb u t 10 2 3 3 +
    (1179369/1024)*bb u t 10 2 4 2 +
    (202425/512)*bb u t 10 2 5 1 +
    (466587/8192)*bb u t 10 2 6 0 +
    21*bb u t 11 1 0 6 +
    (215/2)*bb u t 11 1 1 5 +
    (7269/32)*bb u t 11 1 2 4 +
    (1007/4)*bb u t 11 1 3 3 +
    (39487/256)*bb u t 11 1 4 2 +
    (6447/128)*bb u t 11 1 5 1 +
    (14481/2048)*bb u t 11 1 6 0 +
    (3/2)*bb u t 12 0 0 6 +
    (29/4)*bb u t 12 0 1 5 +
    (915/64)*bb u t 12 0 2 4 +
    (29/2)*bb u t 12 0 3 3 +
    (2033/256)*bb u t 12 0 4 2 +
    (297/128)*bb u t 12 0 5 1 +
    (1285/4096)*bb u t 12 0 6 0

theorem mh_opp_rootRL_identity (u t : ℝ) :
    g_mh_opp ((1/2)+(1/2)*u) (0+(1/2)*t)=mh_opp_rootRL_bernstein u t := by
  unfold g_mh_opp mh_opp_rootRL_bernstein bb
  ring

theorem mh_opp_rootRL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_mh_opp ((1/2)+(1/2)*u) (0+(1/2)*t) := by
  rw [mh_opp_rootRL_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold mh_opp_rootRL_bernstein bb
  positivity

def mh_opp_rootRR_bernstein (u t : ℝ) : ℝ :=
    (51657397/16777216)*bb u t 0 12 0 6 +
    (75423423/4194304)*bb u t 0 12 1 5 +
    (182939531/4194304)*bb u t 0 12 2 4 +
    (29472473/524288)*bb u t 0 12 3 3 +
    (42555771/1048576)*bb u t 0 12 4 2 +
    (4077023/262144)*bb u t 0 12 5 1 +
    (647397/262144)*bb u t 0 12 6 0 +
    (73488483/2097152)*bb u t 1 11 0 6 +
    (106667745/524288)*bb u t 1 11 1 5 +
    (256994849/524288)*bb u t 1 11 2 4 +
    (41086827/65536)*bb u t 1 11 3 3 +
    (58804005/131072)*bb u t 1 11 4 2 +
    (5576105/32768)*bb u t 1 11 5 1 +
    (874775/32768)*bb u t 1 11 6 0 +
    (380041515/2097152)*bb u t 2 10 0 6 +
    (547787973/524288)*bb u t 2 10 1 5 +
    (1309337739/524288)*bb u t 2 10 2 4 +
    (207427497/65536)*bb u t 2 10 3 3 +
    (293752825/131072)*bb u t 2 10 4 2 +
    (27512513/32768)*bb u t 2 10 5 1 +
    (4252673/32768)*bb u t 2 10 6 0 +
    (294793709/524288)*bb u t 3 9 0 6 +
    (421415475/131072)*bb u t 3 9 1 5 +
    (997854053/131072)*bb u t 3 9 2 4 +
    (156384119/16384)*bb u t 3 9 3 3 +
    (218711191/32768)*bb u t 3 9 4 2 +
    (20184415/8192)*bb u t 3 9 5 1 +
    (3064599/8192)*bb u t 3 9 6 0 +
    (1220124219/1048576)*bb u t 4 8 0 6 +
    (1727223385/262144)*bb u t 4 8 1 5 +
    (4044792433/262144)*bb u t 4 8 2 4 +
    (625930899/32768)*bb u t 4 8 3 3 +
    (862710241/65536)*bb u t 4 8 4 2 +
    (78263365/16384)*bb u t 4 8 5 1 +
    (11634939/16384)*bb u t 4 8 6 0 +
    (110614363/65536)*bb u t 5 7 0 6 +
    (154784121/16384)*bb u t 5 7 1 5 +
    (357805105/16384)*bb u t 5 7 2 4 +
    (54568715/2048)*bb u t 5 7 3 3 +
    (73981093/4096)*bb u t 5 7 4 2 +
    (6585081/1024)*bb u t 5 7 5 1 +
    (956383/1024)*bb u t 5 7 6 0 +
    (114933181/65536)*bb u t 6 6 0 6 +
    (158635015/16384)*bb u t 6 6 1 5 +
    (361250475/16384)*bb u t 6 6 2 4 +
    (54205485/2048)*bb u t 6 6 3 3 +
    (72221097/4096)*bb u t 6 6 4 2 +
    (6309445/1024)*bb u t 6 6 5 1 +
    (896443/1024)*bb u t 6 6 6 0 +
    (21445705/16384)*bb u t 7 5 0 6 +
    (29121627/4096)*bb u t 7 5 1 5 +
    (65201191/4096)*bb u t 7 5 2 4 +
    (9619553/512)*bb u t 7 5 3 3 +
    (12620965/1024)*bb u t 7 5 4 2 +
    (1089057/256)*bb u t 7 5 5 1 +
    (153127/256)*bb u t 7 5 6 0 +
    (45319563/65536)*bb u t 8 4 0 6 +
    (60357025/16384)*bb u t 8 4 1 5 +
    (132678661/16384)*bb u t 8 4 2 4 +
    (19292943/2048)*bb u t 8 4 3 3 +
    (25162357/4096)*bb u t 8 4 4 2 +
    (2188945/1024)*bb u t 8 4 5 1 +
    (315003/1024)*bb u t 8 4 6 0 +
    (2041943/8192)*bb u t 9 3 0 6 +
    (2656845/2048)*bb u t 9 3 1 5 +
    (5738021/2048)*bb u t 9 3 2 4 +
    (830783/256)*bb u t 9 3 3 3 +
    (1106137/512)*bb u t 9 3 4 2 +
    (101725/128)*bb u t 9 3 5 1 +
    (15963/128)*bb u t 9 3 6 0 +
    (466587/8192)*bb u t 10 2 0 6 +
    (590061/2048)*bb u t 10 2 1 5 +
    (1260543/2048)*bb u t 10 2 2 4 +
    (187269/256)*bb u t 10 2 3 3 +
    (270469/512)*bb u t 10 2 4 2 +
    (28421/128)*bb u t 10 2 5 1 +
    (5177/128)*bb u t 10 2 6 0 +
    (14481/2048)*bb u t 11 1 0 6 +
    (17655/512)*bb u t 11 1 1 5 +
    (38309/512)*bb u t 11 1 2 4 +
    (6327/64)*bb u t 11 1 3 3 +
    (11031/128)*bb u t 11 1 4 2 +
    (1415/32)*bb u t 11 1 5 1 +
    (299/32)*bb u t 11 1 6 0 +
    (1285/4096)*bb u t 12 0 0 6 +
    (1479/1024)*bb u t 12 0 1 5 +
    (3647/1024)*bb u t 12 0 2 4 +
    (821/128)*bb u t 12 0 3 3 +
    (1935/256)*bb u t 12 0 4 2 +
    (299/64)*bb u t 12 0 5 1 +
    (69/64)*bb u t 12 0 6 0

theorem mh_opp_rootRR_identity (u t : ℝ) :
    g_mh_opp ((1/2)+(1/2)*u) ((1/2)+(1/2)*t)=mh_opp_rootRR_bernstein u t := by
  unfold g_mh_opp mh_opp_rootRR_bernstein bb
  ring

theorem mh_opp_rootRR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_mh_opp ((1/2)+(1/2)*u) ((1/2)+(1/2)*t) := by
  rw [mh_opp_rootRR_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold mh_opp_rootRR_bernstein bb
  positivity

theorem mh_opp_rootR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_mh_opp ((1/2)+(1/2)*u) (0+1*t) := by
  by_cases h : t ≤ 1/2
  · have hp := mh_opp_rootRL_nonneg u (2*t) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring
  · have hp := mh_opp_rootRR_nonneg u (2*t-1) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring

theorem mh_opp_root_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_mh_opp (0+1*u) (0+1*t) := by
  by_cases h : u ≤ 1/2
  · have hp := mh_opp_rootL_nonneg (2*u) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring
  · have hp := mh_opp_rootR_nonneg (2*u-1) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring

theorem mh_opp_unit_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_mh_opp u t := by simpa using mh_opp_root_nonneg u t hu hu1 ht ht1

theorem mh_opp_triangle_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ popp (1/2) 5 u (u*t) := by
  rw [mh_opp_triangle_identity]
  exact mh_opp_unit_nonneg u t hu hu1 ht ht1

theorem mh_opp_square_nonneg (u v : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ popp (1/2) 5 u v :=
  square_from_triangle (popp (1/2) 5) (popp_symmetry (1/2) 5)
    mh_opp_triangle_nonneg u v hu hu1 hv hv1

def g_m3h_adj (u t : ℝ) : ℝ :=
  ((9/64))*u^10*t^6 + ((-9/16))*u^8*t^6 + ((-9/16))*u^8*t^4 + ((-9/8))*u^6*t^6 + ((9/4))*u^6*t^4 + ((-9/8))*u^6*t^2 + ((31/8))*u^4*t^4 + ((31/8))*u^4*t^2 + ((3/2))*u^3*t^4 + ((3/2))*u^3*t^1 + (14)*u^2*t^2 + ((-5/2))*u^1*t^3 + (-3)*u^1*t^2 + (-3)*u^1*t^1 + ((-5/2))*u^1*t^0 + (3)*u^0*t^2 + (-4)*u^0*t^1 + (3)*u^0*t^0

theorem m3h_adj_triangle_identity (u t : ℝ) :
    padj (3/2) 9 u (u*t)=u^2*g_m3h_adj u t := by
  unfold padj lo  g_m3h_adj
  ring

def m3h_adj_rootLL_bernstein (u t : ℝ) : ℝ :=
    3*bb u t 0 10 0 6 +
    16*bb u t 0 10 1 5 +
    (143/4)*bb u t 0 10 2 4 +
    43*bb u t 0 10 3 3 +
    (59/2)*bb u t 0 10 4 2 +
    11*bb u t 0 10 5 1 +
    (7/4)*bb u t 0 10 6 0 +
    (115/4)*bb u t 1 9 0 6 +
    (607/4)*bb u t 1 9 1 5 +
    (2677/8)*bb u t 1 9 2 4 +
    (12667/32)*bb u t 1 9 3 3 +
    (8513/32)*bb u t 1 9 4 2 +
    (3097/32)*bb u t 1 9 5 1 +
    (479/32)*bb u t 1 9 6 0 +
    (495/4)*bb u t 2 8 0 6 +
    (2583/4)*bb u t 2 8 1 5 +
    (5615/4)*bb u t 2 8 2 4 +
    (52195/32)*bb u t 2 8 3 3 +
    (34305/32)*bb u t 2 8 4 2 +
    (12145/32)*bb u t 2 8 5 1 +
    (1819/32)*bb u t 2 8 6 0 +
    315*bb u t 3 7 0 6 +
    (51939/32)*bb u t 3 7 1 5 +
    (111167/32)*bb u t 3 7 2 4 +
    (63349/16)*bb u t 3 7 3 3 +
    (650259/256)*bb u t 3 7 4 2 +
    (111695/128)*bb u t 3 7 5 1 +
    (32251/256)*bb u t 3 7 6 0 +
    525*bb u t 4 6 0 6 +
    (85365/32)*bb u t 4 6 1 5 +
    (2874287/512)*bb u t 4 6 2 4 +
    (802007/128)*bb u t 4 6 3 3 +
    (8019247/2048)*bb u t 4 6 4 2 +
    (1332575/1024)*bb u t 4 6 5 1 +
    (369027/2048)*bb u t 4 6 6 0 +
    (1197/2)*bb u t 5 5 0 6 +
    (95823/32)*bb u t 5 5 1 5 +
    (1583605/256)*bb u t 5 5 2 4 +
    (431965/64)*bb u t 5 5 3 3 +
    (4198545/1024)*bb u t 5 5 4 2 +
    (672977/512)*bb u t 5 5 5 1 +
    (177901/1024)*bb u t 5 5 6 0 +
    (945/2)*bb u t 6 4 0 6 +
    (74361/32)*bb u t 6 4 1 5 +
    (9633403/2048)*bb u t 6 4 2 4 +
    (2563963/512)*bb u t 6 4 3 3 +
    (12088575/4096)*bb u t 6 4 4 2 +
    (1865191/2048)*bb u t 6 4 5 1 +
    (3756415/32768)*bb u t 6 4 6 0 +
    255*bb u t 7 3 0 6 +
    (39369/32)*bb u t 7 3 1 5 +
    (1246771/512)*bb u t 7 3 2 4 +
    (323131/128)*bb u t 7 3 3 3 +
    (1475911/1024)*bb u t 7 3 4 2 +
    (219263/512)*bb u t 7 3 5 1 +
    (422463/8192)*bb u t 7 3 6 0 +
    90*bb u t 8 2 0 6 +
    (13599/32)*bb u t 8 2 1 5 +
    (840167/1024)*bb u t 8 2 2 4 +
    (211607/256)*bb u t 8 2 3 3 +
    (29955831/65536)*bb u t 8 2 4 2 +
    (4307959/32768)*bb u t 8 2 5 1 +
    (4052771/262144)*bb u t 8 2 6 0 +
    (75/4)*bb u t 9 1 0 6 +
    (2765/32)*bb u t 9 1 1 5 +
    (83073/512)*bb u t 9 1 2 4 +
    (20293/128)*bb u t 9 1 3 3 +
    (2788535/32768)*bb u t 9 1 4 2 +
    (394167/16384)*bb u t 9 1 5 1 +
    (380227/131072)*bb u t 9 1 6 0 +
    (7/4)*bb u t 10 0 0 6 +
    (251/32)*bb u t 10 0 1 5 +
    (29235/2048)*bb u t 10 0 2 4 +
    (6915/512)*bb u t 10 0 3 3 +
    (464295/65536)*bb u t 10 0 4 2 +
    (66599/32768)*bb u t 10 0 5 1 +
    (1141945/4194304)*bb u t 10 0 6 0

theorem m3h_adj_rootLL_identity (u t : ℝ) :
    g_m3h_adj (0+(1/2)*u) (0+(1/2)*t)=m3h_adj_rootLL_bernstein u t := by
  unfold g_m3h_adj m3h_adj_rootLL_bernstein bb
  ring

theorem m3h_adj_rootLL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_adj (0+(1/2)*u) (0+(1/2)*t) := by
  rw [m3h_adj_rootLL_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m3h_adj_rootLL_bernstein bb
  positivity

def m3h_adj_rootLRL_bernstein (u t : ℝ) : ℝ :=
    (7/4)*bb u t 0 10 0 6 +
    10*bb u t 0 10 1 5 +
    (49/2)*bb u t 0 10 2 4 +
    33*bb u t 0 10 3 3 +
    (103/4)*bb u t 0 10 4 2 +
    11*bb u t 0 10 5 1 +
    2*bb u t 0 10 6 0 +
    (1039/64)*bb u t 1 9 0 6 +
    (5851/64)*bb u t 1 9 1 5 +
    (14123/64)*bb u t 1 9 2 4 +
    (18757/64)*bb u t 1 9 3 3 +
    (7229/32)*bb u t 1 9 4 2 +
    (1529/16)*bb u t 1 9 5 1 +
    (69/4)*bb u t 1 9 6 0 +
    (4325/64)*bb u t 2 8 0 6 +
    (23971/64)*bb u t 2 8 1 5 +
    (56911/64)*bb u t 2 8 2 4 +
    (74389/64)*bb u t 2 8 3 3 +
    (7067/8)*bb u t 2 8 4 2 +
    (5911/16)*bb u t 2 8 5 1 +
    (529/8)*bb u t 2 8 6 0 +
    (340379/2048)*bb u t 3 7 0 6 +
    (927011/1024)*bb u t 3 7 1 5 +
    (4321243/2048)*bb u t 3 7 2 4 +
    (693323/256)*bb u t 3 7 3 3 +
    (259177/128)*bb u t 3 7 4 2 +
    (213881/256)*bb u t 3 7 5 1 +
    (9475/64)*bb u t 3 7 6 0 +
    (8762475/32768)*bb u t 4 6 0 6 +
    (23415259/16384)*bb u t 4 6 1 5 +
    (106918239/32768)*bb u t 4 6 2 4 +
    (16800463/4096)*bb u t 4 6 3 3 +
    (24642525/8192)*bb u t 4 6 4 2 +
    (2501519/2048)*bb u t 4 6 5 1 +
    (218991/1024)*bb u t 4 6 6 0 +
    (4818313/16384)*bb u t 5 5 0 6 +
    (12610969/8192)*bb u t 5 5 1 5 +
    (56265317/16384)*bb u t 5 5 2 4 +
    (8631157/2048)*bb u t 5 5 3 3 +
    (12375287/4096)*bb u t 5 5 4 2 +
    (1232249/1024)*bb u t 5 5 5 1 +
    (106325/512)*bb u t 5 5 6 0 +
    (469502191/2097152)*bb u t 6 4 0 6 +
    (600643097/524288)*bb u t 6 4 1 5 +
    (1305552323/524288)*bb u t 6 4 2 4 +
    (194783203/65536)*bb u t 6 4 3 3 +
    (67957187/32768)*bb u t 6 4 4 2 +
    (1652657/2048)*bb u t 6 4 5 1 +
    (140129/1024)*bb u t 6 4 6 0 +
    (61076079/524288)*bb u t 7 3 0 6 +
    (76233433/131072)*bb u t 7 3 1 5 +
    (160954275/131072)*bb u t 7 3 2 4 +
    (23254979/16384)*bb u t 7 3 3 3 +
    (7856379/8192)*bb u t 7 3 4 2 +
    (185737/512)*bb u t 7 3 5 1 +
    (15423/256)*bb u t 7 3 6 0 +
    (2661542675/67108864)*bb u t 8 2 0 6 +
    (3234852427/16777216)*bb u t 8 2 1 5 +
    (826643657/2097152)*bb u t 8 2 2 4 +
    (57559547/131072)*bb u t 8 2 3 3 +
    (1198115215/4194304)*bb u t 8 2 4 2 +
    (109543873/1048576)*bb u t 8 2 5 1 +
    (8880631/524288)*bb u t 8 2 6 0 +
    (267760531/33554432)*bb u t 9 1 0 6 +
    (316342731/8388608)*bb u t 9 1 1 5 +
    (78043801/1048576)*bb u t 9 1 2 4 +
    (5214179/65536)*bb u t 9 1 3 3 +
    (103900047/2097152)*bb u t 9 1 4 2 +
    (9142721/524288)*bb u t 9 1 5 1 +
    (723447/262144)*bb u t 9 1 6 0 +
    (3096669385/4294967296)*bb u t 10 0 0 6 +
    (3551963867/1073741824)*bb u t 10 0 1 5 +
    (6754179719/1073741824)*bb u t 10 0 2 4 +
    (863368237/134217728)*bb u t 10 0 3 3 +
    (1026360391/268435456)*bb u t 10 0 4 2 +
    (86995035/67108864)*bb u t 10 0 5 1 +
    (13564809/67108864)*bb u t 10 0 6 0

theorem m3h_adj_rootLRL_identity (u t : ℝ) :
    g_m3h_adj (0+(1/4)*u) ((1/2)+(1/2)*t)=m3h_adj_rootLRL_bernstein u t := by
  unfold g_m3h_adj m3h_adj_rootLRL_bernstein bb
  ring

theorem m3h_adj_rootLRL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_adj (0+(1/4)*u) ((1/2)+(1/2)*t) := by
  rw [m3h_adj_rootLRL_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m3h_adj_rootLRL_bernstein bb
  positivity

def m3h_adj_rootLRR_bernstein (u t : ℝ) : ℝ :=
    (3096669385/4294967296)*bb u t 0 10 0 6 +
    (3551963867/1073741824)*bb u t 0 10 1 5 +
    (6754179719/1073741824)*bb u t 0 10 2 4 +
    (863368237/134217728)*bb u t 0 10 3 3 +
    (1026360391/268435456)*bb u t 0 10 4 2 +
    (86995035/67108864)*bb u t 0 10 5 1 +
    (13564809/67108864)*bb u t 0 10 6 0 +
    (6915009933/1073741824)*bb u t 1 9 0 6 +
    (7636851943/268435456)*bb u t 1 9 1 5 +
    (13791685539/268435456)*bb u t 1 9 2 4 +
    (1647181537/33554432)*bb u t 1 9 3 3 +
    (1807000451/67108864)*bb u t 1 9 4 2 +
    (142408103/16777216)*bb u t 1 9 5 1 +
    (21523437/16777216)*bb u t 1 9 6 0 +
    (27704739269/1073741824)*bb u t 2 8 0 6 +
    (29382599791/268435456)*bb u t 2 8 1 5 +
    (50122640443/268435456)*bb u t 2 8 2 4 +
    (5532941033/33554432)*bb u t 2 8 3 3 +
    (5509633963/67108864)*bb u t 2 8 4 2 +
    (401271247/16777216)*bb u t 2 8 5 1 +
    (61185653/16777216)*bb u t 2 8 6 0 +
    (4101952535/67108864)*bb u t 3 7 0 6 +
    (4172510885/16777216)*bb u t 3 7 1 5 +
    (6708019177/16777216)*bb u t 3 7 2 4 +
    (682193443/2097152)*bb u t 3 7 3 3 +
    (619569721/4194304)*bb u t 3 7 4 2 +
    (44134469/1048576)*bb u t 3 7 5 1 +
    (7774247/1048576)*bb u t 3 7 6 0 +
    (12747010385/134217728)*bb u t 4 6 0 6 +
    (12454423091/33554432)*bb u t 4 6 1 5 +
    (18975634207/33554432)*bb u t 4 6 2 4 +
    (1815951157/4194304)*bb u t 4 6 3 3 +
    (1630313407/8388608)*bb u t 4 6 4 2 +
    (138090419/2097152)*bb u t 4 6 5 1 +
    (31727729/2097152)*bb u t 4 6 6 0 +
    (3402014903/33554432)*bb u t 5 5 0 6 +
    (3212628133/8388608)*bb u t 5 5 1 5 +
    (4736354425/8388608)*bb u t 5 5 2 4 +
    (457513043/1048576)*bb u t 5 5 3 3 +
    (487416697/2097152)*bb u t 5 5 4 2 +
    (56486245/524288)*bb u t 5 5 5 1 +
    (14993591/524288)*bb u t 5 5 6 0 +
    (2536214273/33554432)*bb u t 6 4 0 6 +
    (2346217571/8388608)*bb u t 6 4 1 5 +
    (3493877023/8388608)*bb u t 6 4 2 4 +
    (382136245/1048576)*bb u t 6 4 3 3 +
    (544740271/2097152)*bb u t 6 4 4 2 +
    (77169347/524288)*bb u t 6 4 5 1 +
    (20688209/524288)*bb u t 6 4 6 0 +
    (163763831/4194304)*bb u t 7 3 0 6 +
    (151817861/1048576)*bb u t 7 3 1 5 +
    (242910889/1048576)*bb u t 7 3 2 4 +
    (32873443/131072)*bb u t 7 3 3 3 +
    (59323225/262144)*bb u t 7 3 4 2 +
    (8984357/65536)*bb u t 7 3 5 1 +
    (2337383/65536)*bb u t 7 3 6 0 +
    (225737237/16777216)*bb u t 8 2 0 6 +
    (216414271/4194304)*bb u t 8 2 1 5 +
    (394767931/4194304)*bb u t 8 2 2 4 +
    (66358889/524288)*bb u t 8 2 3 3 +
    (136202683/1048576)*bb u t 8 2 4 2 +
    (20778175/262144)*bb u t 8 2 5 1 +
    (5230997/262144)*bb u t 8 2 6 0 +
    (11793357/4194304)*bb u t 9 1 0 6 +
    (12110887/1048576)*bb u t 9 1 1 5 +
    (25968675/1048576)*bb u t 9 1 2 4 +
    (5139809/131072)*bb u t 9 1 3 3 +
    (11160131/262144)*bb u t 9 1 4 2 +
    (1682663/65536)*bb u t 9 1 5 1 +
    (412013/65536)*bb u t 9 1 6 0 +
    (1141945/4194304)*bb u t 10 0 0 6 +
    (1294667/1048576)*bb u t 10 0 1 5 +
    (3246215/1048576)*bb u t 10 0 2 4 +
    (712365/131072)*bb u t 10 0 3 3 +
    (1577335/262144)*bb u t 10 0 4 2 +
    (234027/65536)*bb u t 10 0 5 1 +
    (56041/65536)*bb u t 10 0 6 0

theorem m3h_adj_rootLRR_identity (u t : ℝ) :
    g_m3h_adj ((1/4)+(1/4)*u) ((1/2)+(1/2)*t)=m3h_adj_rootLRR_bernstein u t := by
  unfold g_m3h_adj m3h_adj_rootLRR_bernstein bb
  ring

theorem m3h_adj_rootLRR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_adj ((1/4)+(1/4)*u) ((1/2)+(1/2)*t) := by
  rw [m3h_adj_rootLRR_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m3h_adj_rootLRR_bernstein bb
  positivity

theorem m3h_adj_rootLR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_adj (0+(1/2)*u) ((1/2)+(1/2)*t) := by
  by_cases h : u ≤ 1/2
  · have hp := m3h_adj_rootLRL_nonneg (2*u) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring
  · have hp := m3h_adj_rootLRR_nonneg (2*u-1) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring

theorem m3h_adj_rootL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_adj (0+(1/2)*u) (0+1*t) := by
  by_cases h : t ≤ 1/2
  · have hp := m3h_adj_rootLL_nonneg u (2*t) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring
  · have hp := m3h_adj_rootLR_nonneg u (2*t-1) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring

def m3h_adj_rootRLL_bernstein (u t : ℝ) : ℝ :=
    (7/4)*bb u t 0 10 0 6 +
    (251/32)*bb u t 0 10 1 5 +
    (29235/2048)*bb u t 0 10 2 4 +
    (6915/512)*bb u t 0 10 3 3 +
    (464295/65536)*bb u t 0 10 4 2 +
    (66599/32768)*bb u t 0 10 5 1 +
    (1141945/4194304)*bb u t 0 10 6 0 +
    (135/8)*bb u t 1 9 0 6 +
    (4765/64)*bb u t 1 9 1 5 +
    (272379/2048)*bb u t 1 9 2 4 +
    (63139/512)*bb u t 1 9 3 3 +
    (2087945/32768)*bb u t 1 9 4 2 +
    (302409/16384)*bb u t 1 9 5 1 +
    (11045543/4194304)*bb u t 1 9 6 0 +
    (585/8)*bb u t 2 8 0 6 +
    (40599/128)*bb u t 2 8 1 5 +
    (4548625/8192)*bb u t 2 8 2 4 +
    (1032145/2048)*bb u t 2 8 3 3 +
    (4213401/16384)*bb u t 2 8 4 2 +
    (624721/8192)*bb u t 2 8 5 1 +
    (198815933/16777216)*bb u t 2 8 6 0 +
    (375/2)*bb u t 3 7 0 6 +
    (204387/256)*bb u t 3 7 1 5 +
    (5599931/4096)*bb u t 3 7 2 4 +
    (1242371/1024)*bb u t 3 7 3 3 +
    (40228345/65536)*bb u t 3 7 4 2 +
    (6214841/32768)*bb u t 3 7 5 1 +
    (137208909/4194304)*bb u t 3 7 6 0 +
    315*bb u t 4 6 0 6 +
    (336525/256)*bb u t 4 6 1 5 +
    (71997901/32768)*bb u t 4 6 2 4 +
    (15596941/8192)*bb u t 4 6 3 3 +
    (503762709/524288)*bb u t 4 6 4 2 +
    (82833365/262144)*bb u t 4 6 5 1 +
    (2054200657/33554432)*bb u t 4 6 6 0 +
    (1449/4)*bb u t 5 5 0 6 +
    (378567/256)*bb u t 5 5 1 5 +
    (78850427/32768)*bb u t 5 5 2 4 +
    (16656827/8192)*bb u t 5 5 3 3 +
    (33834249/32768)*bb u t 5 5 4 2 +
    (6063325/16384)*bb u t 5 5 5 1 +
    (2709720437/33554432)*bb u t 5 5 6 0 +
    (1155/4)*bb u t 6 4 0 6 +
    (294525/256)*bb u t 6 4 1 5 +
    (238143047/131072)*bb u t 6 4 2 4 +
    (48988487/32768)*bb u t 6 4 3 3 +
    (810997871/1048576)*bb u t 6 4 4 2 +
    (162232207/524288)*bb u t 6 4 5 1 +
    (10141169577/134217728)*bb u t 6 4 6 0 +
    (315/2)*bb u t 7 3 0 6 +
    (156393/256)*bb u t 7 3 1 5 +
    (30561941/32768)*bb u t 7 3 2 4 +
    (6113621/8192)*bb u t 7 3 3 3 +
    (419546379/1048576)*bb u t 7 3 4 2 +
    (95683211/524288)*bb u t 7 3 5 1 +
    (3301060669/67108864)*bb u t 7 3 6 0 +
    (225/4)*bb u t 8 2 0 6 +
    (54207/256)*bb u t 8 2 1 5 +
    (20381039/65536)*bb u t 8 2 2 4 +
    (3959279/16384)*bb u t 8 2 3 3 +
    (2304958215/16777216)*bb u t 8 2 4 2 +
    (608477959/8388608)*bb u t 8 2 5 1 +
    (22766457317/1073741824)*bb u t 8 2 6 0 +
    (95/8)*bb u t 9 1 0 6 +
    (11065/256)*bb u t 9 1 1 5 +
    (994211/16384)*bb u t 9 1 2 4 +
    (187331/4096)*bb u t 9 1 3 3 +
    (238324031/8388608)*bb u t 9 1 4 2 +
    (73314623/4194304)*bb u t 9 1 5 1 +
    (5840526151/1073741824)*bb u t 9 1 6 0 +
    (9/8)*bb u t 10 0 0 6 +
    (1009/256)*bb u t 10 0 1 5 +
    (687439/131072)*bb u t 10 0 2 4 +
    (125519/32768)*bb u t 10 0 3 3 +
    (45296791/16777216)*bb u t 10 0 4 2 +
    (16191127/8388608)*bb u t 10 0 5 1 +
    (2699591857/4294967296)*bb u t 10 0 6 0

theorem m3h_adj_rootRLL_identity (u t : ℝ) :
    g_m3h_adj ((1/2)+(1/4)*u) (0+(1/2)*t)=m3h_adj_rootRLL_bernstein u t := by
  unfold g_m3h_adj m3h_adj_rootRLL_bernstein bb
  ring

theorem m3h_adj_rootRLL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_adj ((1/2)+(1/4)*u) (0+(1/2)*t) := by
  rw [m3h_adj_rootRLL_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m3h_adj_rootRLL_bernstein bb
  positivity

def m3h_adj_rootRLRLL_bernstein (u t : ℝ) : ℝ :=
    (9/8)*bb u t 0 10 0 6 +
    (2737/512)*bb u t 0 10 1 5 +
    (5482319/524288)*bb u t 0 10 2 4 +
    (1420879/131072)*bb u t 0 10 3 3 +
    (1710420887/268435456)*bb u t 0 10 4 2 +
    (277904279/134217728)*bb u t 0 10 5 1 +
    (83323504049/274877906944)*bb u t 0 10 6 0 +
    (175/16)*bb u t 1 9 0 6 +
    (52805/1024)*bb u t 1 9 1 5 +
    (52421141/524288)*bb u t 1 9 2 4 +
    (13463701/131072)*bb u t 1 9 3 3 +
    (8046405709/134217728)*bb u t 1 9 4 2 +
    (1306661965/67108864)*bb u t 1 9 5 1 +
    (792773534161/274877906944)*bb u t 1 9 6 0 +
    (765/16)*bb u t 2 8 0 6 +
    (457857/2048)*bb u t 2 8 1 5 +
    (900526417/2097152)*bb u t 2 8 2 4 +
    (229048657/524288)*bb u t 2 8 3 3 +
    (8492042877/33554432)*bb u t 2 8 4 2 +
    (1379358269/16777216)*bb u t 2 8 5 1 +
    (13581055016357/1099511627776)*bb u t 2 8 6 0 +
    (495/4)*bb u t 3 7 0 6 +
    (2349315/4096)*bb u t 3 7 1 5 +
    (1143544189/1048576)*bb u t 3 7 2 4 +
    (287821309/262144)*bb u t 3 7 3 3 +
    (169402475379/268435456)*bb u t 3 7 4 2 +
    (27548462963/134217728)*bb u t 3 7 5 1 +
    (8621405913835/274877906944)*bb u t 3 7 6 0 +
    210*bb u t 4 6 0 6 +
    (3949533/4096)*bb u t 4 6 1 5 +
    (15212936825/8388608)*bb u t 4 6 2 4 +
    (3785603705/2097152)*bb u t 4 6 3 3 +
    (2209658885293/2147483648)*bb u t 4 6 4 2 +
    (360178053293/1073741824)*bb u t 4 6 5 1 +
    (115019809555113/2199023255552)*bb u t 4 6 6 0 +
    (1953/8)*bb u t 5 5 0 6 +
    (4545639/4096)*bb u t 5 5 1 5 +
    (17303804477/8388608)*bb u t 5 5 2 4 +
    (4252704317/2097152)*bb u t 5 5 3 3 +
    (615118398219/536870912)*bb u t 5 5 4 2 +
    (100642760203/268435456)*bb u t 5 5 5 1 +
    (131665265140883/2199023255552)*bb u t 5 5 6 0 +
    (1575/8)*bb u t 6 4 0 6 +
    (3626805/4096)*bb u t 6 4 1 5 +
    (54521498335/33554432)*bb u t 6 4 2 4 +
    (13217905375/8388608)*bb u t 6 4 3 3 +
    (3787745035323/4294967296)*bb u t 6 4 4 2 +
    (623160641083/2147483648)*bb u t 6 4 5 1 +
    (419229483143185/8796093022208)*bb u t 6 4 6 0 +
    (435/4)*bb u t 7 3 0 6 +
    (1980489/4096)*bb u t 7 3 1 5 +
    (7339773529/8388608)*bb u t 7 3 2 4 +
    (1752742489/2097152)*bb u t 7 3 3 3 +
    (1988710382809/4294967296)*bb u t 7 3 4 2 +
    (329713546457/2147483648)*bb u t 7 3 5 1 +
    (114608555425563/4398046511104)*bb u t 7 3 6 0 +
    (315/8)*bb u t 8 2 0 6 +
    (708255/4096)*bb u t 8 2 1 5 +
    (5169676127/16777216)*bb u t 8 2 2 4 +
    (1213892447/4194304)*bb u t 8 2 3 3 +
    (10897162072359/68719476736)*bb u t 8 2 4 2 +
    (1825648521511/34359738368)*bb u t 8 2 5 1 +
    (659313455824829/70368744177664)*bb u t 8 2 6 0 +
    (135/16)*bb u t 9 1 0 6 +
    (149753/4096)*bb u t 9 1 1 5 +
    (33584371/524288)*bb u t 9 1 2 4 +
    (7737651/131072)*bb u t 9 1 3 3 +
    (1097936863951/34359738368)*bb u t 9 1 4 2 +
    (186522206927/17179869184)*bb u t 9 1 5 1 +
    (140819442286065/70368744177664)*bb u t 9 1 6 0 +
    (13/16)*bb u t 10 0 0 6 +
    (14213/4096)*bb u t 10 0 1 5 +
    (200189863/33554432)*bb u t 10 0 2 4 +
    (45135783/8388608)*bb u t 10 0 3 3 +
    (197449718839/68719476736)*bb u t 10 0 4 2 +
    (34166193207/34359738368)*bb u t 10 0 5 1 +
    (54292749891961/281474976710656)*bb u t 10 0 6 0

theorem m3h_adj_rootRLRLL_identity (u t : ℝ) :
    g_m3h_adj ((3/4)+(1/8)*u) (0+(1/4)*t)=m3h_adj_rootRLRLL_bernstein u t := by
  unfold g_m3h_adj m3h_adj_rootRLRLL_bernstein bb
  ring

theorem m3h_adj_rootRLRLL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_adj ((3/4)+(1/8)*u) (0+(1/4)*t) := by
  rw [m3h_adj_rootRLRLL_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m3h_adj_rootRLRLL_bernstein bb
  positivity

def m3h_adj_rootRLRLRL_bernstein (u t : ℝ) : ℝ :=
    (13/16)*bb u t 0 10 0 6 +
    (34181/8192)*bb u t 0 10 1 5 +
    (1191298983/134217728)*bb u t 0 10 2 4 +
    (336361383/33554432)*bb u t 0 10 3 3 +
    (6988704091191/1099511627776)*bb u t 0 10 4 2 +
    (1184931122231/549755813888)*bb u t 0 10 5 1 +
    (5542164442155385/18014398509481984)*bb u t 0 10 6 0 +
    (125/16)*bb u t 1 9 0 6 +
    (326507/8192)*bb u t 1 9 1 5 +
    (2823991059/33554432)*bb u t 1 9 2 4 +
    (790915859/8388608)*bb u t 1 9 3 3 +
    (32587209144151/549755813888)*bb u t 1 9 4 2 +
    (5479672805207/274877906944)*bb u t 1 9 5 1 +
    (3182305540399707/1125899906842624)*bb u t 1 9 6 0 +
    (135/4)*bb u t 2 8 0 6 +
    (1400481/8192)*bb u t 2 8 1 5 +
    (24030551381/67108864)*bb u t 2 8 2 4 +
    (6670003541/16777216)*bb u t 2 8 3 3 +
    (272198069027511/1099511627776)*bb u t 2 8 4 2 +
    (45345256080055/549755813888)*bb u t 2 8 5 1 +
    (3267060074683697/281474976710656)*bb u t 2 8 6 0 +
    (345/4)*bb u t 3 7 0 6 +
    (3551319/8192)*bb u t 3 7 1 5 +
    (30197556783/33554432)*bb u t 3 7 2 4 +
    (8297913903/8388608)*bb u t 3 7 3 3 +
    (10468026912425/17179869184)*bb u t 3 7 4 2 +
    (1725285340841/8589934592)*bb u t 3 7 5 1 +
    (123240359573381/4398046511104)*bb u t 3 7 6 0 +
    (1155/8)*bb u t 4 6 0 6 +
    (5894343/8192)*bb u t 4 6 1 5 +
    (198508917351/134217728)*bb u t 4 6 2 4 +
    (53933224551/33554432)*bb u t 4 6 3 3 +
    (2099908542725/2147483648)*bb u t 4 6 4 2 +
    (341816567621/1073741824)*bb u t 4 6 5 1 +
    (96696708310373/2199023255552)*bb u t 4 6 6 0 +
    (1323/8)*bb u t 5 5 0 6 +
    (6689025/8192)*bb u t 5 5 1 5 +
    (13924771163/8388608)*bb u t 5 5 2 4 +
    (3734778203/2097152)*bb u t 5 5 3 3 +
    (71665005279/67108864)*bb u t 5 5 4 2 +
    (11495143295/33554432)*bb u t 5 5 5 1 +
    (6427265651333/137438953472)*bb u t 5 5 6 0 +
    (525/4)*bb u t 6 4 0 6 +
    (5254347/8192)*bb u t 6 4 1 5 +
    (337592571/262144)*bb u t 6 4 2 4 +
    (89212971/65536)*bb u t 6 4 3 3 +
    (53855219785/67108864)*bb u t 6 4 4 2 +
    (8486581321/33554432)*bb u t 6 4 5 1 +
    (1169325922313/34359738368)*bb u t 6 4 6 0 +
    (285/4)*bb u t 7 3 0 6 +
    (2819901/8192)*bb u t 7 3 1 5 +
    (22329891/32768)*bb u t 7 3 2 4 +
    (5799861/8192)*bb u t 7 3 3 3 +
    (1715200931/4194304)*bb u t 7 3 4 2 +
    (264418979/2097152)*bb u t 7 3 5 1 +
    (17889958481/1073741824)*bb u t 7 3 6 0 +
    (405/16)*bb u t 8 2 0 6 +
    (123633/1024)*bb u t 8 2 1 5 +
    (7706323/32768)*bb u t 8 2 2 4 +
    (245141/1024)*bb u t 8 2 3 3 +
    (141403047/1048576)*bb u t 8 2 4 2 +
    (21196903/524288)*bb u t 8 2 5 1 +
    (5601979613/1073741824)*bb u t 8 2 6 0 +
    (85/16)*bb u t 9 1 0 6 +
    (3197/128)*bb u t 9 1 1 5 +
    (97785/2048)*bb u t 9 1 2 4 +
    (388485/8192)*bb u t 9 1 3 3 +
    (212029/8192)*bb u t 9 1 4 2 +
    (61243/8192)*bb u t 9 1 5 1 +
    (62640579/67108864)*bb u t 9 1 6 0 +
    (1/2)*bb u t 10 0 0 6 +
    (37/16)*bb u t 10 0 1 5 +
    (1107/256)*bb u t 10 0 2 4 +
    (4267/1024)*bb u t 10 0 3 3 +
    (143025/65536)*bb u t 10 0 4 2 +
    (19601/32768)*bb u t 10 0 5 1 +
    (1192093/16777216)*bb u t 10 0 6 0

theorem m3h_adj_rootRLRLRL_identity (u t : ℝ) :
    g_m3h_adj ((7/8)+(1/8)*u) (0+(1/8)*t)=m3h_adj_rootRLRLRL_bernstein u t := by
  unfold g_m3h_adj m3h_adj_rootRLRLRL_bernstein bb
  ring

theorem m3h_adj_rootRLRLRL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_adj ((7/8)+(1/8)*u) (0+(1/8)*t) := by
  rw [m3h_adj_rootRLRLRL_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m3h_adj_rootRLRLRL_bernstein bb
  positivity

def m3h_adj_rootRLRLRR_bernstein (u t : ℝ) : ℝ :=
    (5542164442155385/18014398509481984)*bb u t 0 10 0 6 +
    (6919537573149803/4503599627370496)*bb u t 0 10 1 5 +
    (14688641056685591/4503599627370496)*bb u t 0 10 2 4 +
    (2158567825063773/562949953421312)*bb u t 0 10 3 3 +
    (3022592570502679/1125899906842624)*bb u t 0 10 4 2 +
    (302822977051755/281474976710656)*bb u t 0 10 5 1 +
    (54292749891961/281474976710656)*bb u t 0 10 6 0 +
    (3182305540399707/1125899906842624)*bb u t 1 9 0 6 +
    (3935731668667153/281474976710656)*bb u t 1 9 1 5 +
    (8307384662481237/281474976710656)*bb u t 1 9 2 4 +
    (1222912470076871/35184372088832)*bb u t 1 9 3 3 +
    (1733030430746453/70368744177664)*bb u t 1 9 4 2 +
    (177414769653521/17592186044416)*bb u t 1 9 5 1 +
    (32661076793435/17592186044416)*bb u t 1 9 6 0 +
    (3267060074683697/281474976710656)*bb u t 2 8 0 6 +
    (3996987445804051/70368744177664)*bb u t 2 8 1 5 +
    (8384649755545759/70368744177664)*bb u t 2 8 2 4 +
    (1238010083440181/8796093022208)*bb u t 2 8 3 3 +
    (1781535125054047/17592186044416)*bb u t 2 8 4 2 +
    (187139618826643/4398046511104)*bb u t 2 8 5 1 +
    (35483577488369/4398046511104)*bb u t 2 8 6 0 +
    (123240359573381/4398046511104)*bb u t 3 7 0 6 +
    (148884555092495/1099511627776)*bb u t 3 7 1 5 +
    (310193879719435/1099511627776)*bb u t 3 7 2 4 +
    (46019880737113/137438953472)*bb u t 3 7 3 3 +
    (67539383944267/274877906944)*bb u t 3 7 4 2 +
    (7315539244175/68719476736)*bb u t 3 7 5 1 +
    (1433143253189/68719476736)*bb u t 3 7 6 0 +
    (96696708310373/2199023255552)*bb u t 4 6 0 6 +
    (115080042309167/549755813888)*bb u t 4 6 1 5 +
    (237926385373675/549755813888)*bb u t 4 6 2 4 +
    (35554471499257/68719476736)*bb u t 4 6 3 3 +
    (53518698644203/137438953472)*bb u t 4 6 4 2 +
    (6011887359023/34359738368)*bb u t 4 6 5 1 +
    (1220640232037/34359738368)*bb u t 4 6 6 0 +
    (6427265651333/137438953472)*bb u t 5 5 0 6 +
    (7510770219919/34359738368)*bb u t 5 5 1 5 +
    (15391200132043/34359738368)*bb u t 5 5 2 4 +
    (2324851529369/4294967296)*bb u t 5 5 3 3 +
    (3616402859467/8589934592)*bb u t 5 5 4 2 +
    (424152032143/2147483648)*bb u t 5 5 5 1 +
    (89522087045/2147483648)*bb u t 5 5 6 0 +
    (1169325922313/34359738368)*bb u t 6 4 0 6 +
    (1335412948763/8589934592)*bb u t 6 4 1 5 +
    (2707708785415/8589934592)*bb u t 6 4 2 4 +
    (415608336301/1073741824)*bb u t 6 4 3 3 +
    (674975805319/2147483648)*bb u t 6 4 4 2 +
    (83307496475/536870912)*bb u t 6 4 5 1 +
    (18328029833/536870912)*bb u t 6 4 6 0 +
    (17889958481/1073741824)*bb u t 7 3 0 6 +
    (19824246131/268435456)*bb u t 7 3 1 5 +
    (39665943679/268435456)*bb u t 7 3 2 4 +
    (6238274773/33554432)*bb u t 7 3 3 3 +
    (10730797375/67108864)*bb u t 7 3 4 2 +
    (1406523635/16777216)*bb u t 7 3 5 1 +
    (323315729/16777216)*bb u t 7 3 6 0 +
    (5601979613/1073741824)*bb u t 8 2 0 6 +
    (5953124503/268435456)*bb u t 8 2 1 5 +
    (11700730867/268435456)*bb u t 8 2 2 4 +
    (1912226129/33554432)*bb u t 8 2 3 3 +
    (3557673715/67108864)*bb u t 8 2 4 2 +
    (500491927/16777216)*bb u t 8 2 5 1 +
    (120426461/16777216)*bb u t 8 2 6 0 +
    (62640579/67108864)*bb u t 9 1 0 6 +
    (62496073/16777216)*bb u t 9 1 1 5 +
    (119587437/16777216)*bb u t 9 1 2 4 +
    (20857807/2097152)*bb u t 9 1 3 3 +
    (43345517/4194304)*bb u t 9 1 4 2 +
    (6625097/1048576)*bb u t 9 1 5 1 +
    (1670595/1048576)*bb u t 9 1 6 0 +
    (1192093/16777216)*bb u t 10 0 0 6 +
    (1067351/4194304)*bb u t 10 0 1 5 +
    (1945715/4194304)*bb u t 10 0 2 4 +
    (384721/524288)*bb u t 10 0 3 3 +
    (942259/1048576)*bb u t 10 0 4 2 +
    (158679/262144)*bb u t 10 0 5 1 +
    (41949/262144)*bb u t 10 0 6 0

theorem m3h_adj_rootRLRLRR_identity (u t : ℝ) :
    g_m3h_adj ((7/8)+(1/8)*u) ((1/8)+(1/8)*t)=m3h_adj_rootRLRLRR_bernstein u t := by
  unfold g_m3h_adj m3h_adj_rootRLRLRR_bernstein bb
  ring

theorem m3h_adj_rootRLRLRR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_adj ((7/8)+(1/8)*u) ((1/8)+(1/8)*t) := by
  rw [m3h_adj_rootRLRLRR_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m3h_adj_rootRLRLRR_bernstein bb
  positivity

theorem m3h_adj_rootRLRLR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_adj ((7/8)+(1/8)*u) (0+(1/4)*t) := by
  by_cases h : t ≤ 1/2
  · have hp := m3h_adj_rootRLRLRL_nonneg u (2*t) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring
  · have hp := m3h_adj_rootRLRLRR_nonneg u (2*t-1) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring

theorem m3h_adj_rootRLRL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_adj ((3/4)+(1/4)*u) (0+(1/4)*t) := by
  by_cases h : u ≤ 1/2
  · have hp := m3h_adj_rootRLRLL_nonneg (2*u) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring
  · have hp := m3h_adj_rootRLRLR_nonneg (2*u-1) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring

def m3h_adj_rootRLRR_bernstein (u t : ℝ) : ℝ :=
    (83323504049/274877906944)*bb u t 0 10 0 6 +
    (107683521299/68719476736)*bb u t 0 10 1 5 +
    (264850399327/68719476736)*bb u t 0 10 2 4 +
    (49931586933/8589934592)*bb u t 0 10 3 3 +
    (93539141471/17179869184)*bb u t 0 10 4 2 +
    (12243704083/4294967296)*bb u t 0 10 5 1 +
    (2699591857/4294967296)*bb u t 0 10 6 0 +
    (94039003479/34359738368)*bb u t 1 9 0 6 +
    (125470285957/8589934592)*bb u t 1 9 1 5 +
    (326723054297/8589934592)*bb u t 1 9 2 4 +
    (65375772403/1073741824)*bb u t 1 9 3 3 +
    (127869810841/2147483648)*bb u t 1 9 4 2 +
    (17156335109/536870912)*bb u t 1 9 5 1 +
    (3828716567/536870912)*bb u t 1 9 6 0 +
    (191293067729/17179869184)*bb u t 2 8 0 6 +
    (266508757651/4294967296)*bb u t 2 8 1 5 +
    (740390863855/4294967296)*bb u t 2 8 2 4 +
    (156884445221/536870912)*bb u t 2 8 3 3 +
    (318122975839/1073741824)*bb u t 2 8 4 2 +
    (43475835379/268435456)*bb u t 2 8 5 1 +
    (9779655041/268435456)*bb u t 2 8 6 0 +
    (14460314753/536870912)*bb u t 3 7 0 6 +
    (21298147939/134217728)*bb u t 3 7 1 5 +
    (63421129183/134217728)*bb u t 3 7 2 4 +
    (14156510837/16777216)*bb u t 3 7 3 3 +
    (29539787119/33554432)*bb u t 3 7 4 2 +
    (4089745411/8388608)*bb u t 3 7 5 1 +
    (924317393/8388608)*bb u t 3 7 6 0 +
    (23090645517/536870912)*bb u t 4 6 0 6 +
    (36403268519/134217728)*bb u t 4 6 1 5 +
    (116295820035/134217728)*bb u t 4 6 2 4 +
    (27146814337/16777216)*bb u t 4 6 3 3 +
    (57882908163/33554432)*bb u t 4 6 4 2 +
    (8082549479/8388608)*bb u t 4 6 5 1 +
    (1830926349/8388608)*bb u t 4 6 6 0 +
    (3188932153/67108864)*bb u t 5 5 0 6 +
    (5441167019/16777216)*bb u t 5 5 1 5 +
    (18591762263/16777216)*bb u t 5 5 2 4 +
    (4501104541/2097152)*bb u t 5 5 3 3 +
    (9746468375/4194304)*bb u t 5 5 4 2 +
    (1367869547/1048576)*bb u t 5 5 5 1 +
    (310024441/1048576)*bb u t 5 5 6 0 +
    (1238665849/33554432)*bb u t 6 4 0 6 +
    (2306090795/8388608)*bb u t 6 4 1 5 +
    (8373348023/8388608)*bb u t 6 4 2 4 +
    (2085243709/1048576)*bb u t 6 4 3 3 +
    (4561977047/2097152)*bb u t 6 4 4 2 +
    (641808491/524288)*bb u t 6 4 5 1 +
    (145357849/524288)*bb u t 6 4 6 0 +
    (41904525/2097152)*bb u t 7 3 0 6 +
    (85451335/524288)*bb u t 7 3 1 5 +
    (326814387/524288)*bb u t 7 3 2 4 +
    (83087633/65536)*bb u t 7 3 3 3 +
    (182906211/131072)*bb u t 7 3 4 2 +
    (25744999/32768)*bb u t 7 3 5 1 +
    (5821437/32768)*bb u t 7 3 6 0 +
    (30346901/4194304)*bb u t 8 2 0 6 +
    (67694143/1048576)*bb u t 8 2 1 5 +
    (270009979/1048576)*bb u t 8 2 2 4 +
    (69626921/131072)*bb u t 8 2 3 3 +
    (153746107/262144)*bb u t 8 2 4 2 +
    (21621055/65536)*bb u t 8 2 5 1 +
    (4878293/65536)*bb u t 8 2 6 0 +
    (831615/524288)*bb u t 9 1 0 6 +
    (2016509/131072)*bb u t 9 1 1 5 +
    (8305713/131072)*bb u t 9 1 2 4 +
    (2160923/16384)*bb u t 9 1 3 3 +
    (4775153/32768)*bb u t 9 1 4 2 +
    (670269/8192)*bb u t 9 1 5 1 +
    (150847/8192)*bb u t 9 1 6 0 +
    (41949/262144)*bb u t 10 0 0 6 +
    (109431/65536)*bb u t 10 0 1 5 +
    (461251/65536)*bb u t 10 0 2 4 +
    (120577/8192)*bb u t 10 0 3 3 +
    (266195/16384)*bb u t 10 0 4 2 +
    (37271/4096)*bb u t 10 0 5 1 +
    (8365/4096)*bb u t 10 0 6 0

theorem m3h_adj_rootRLRR_identity (u t : ℝ) :
    g_m3h_adj ((3/4)+(1/4)*u) ((1/4)+(1/4)*t)=m3h_adj_rootRLRR_bernstein u t := by
  unfold g_m3h_adj m3h_adj_rootRLRR_bernstein bb
  ring

theorem m3h_adj_rootRLRR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_adj ((3/4)+(1/4)*u) ((1/4)+(1/4)*t) := by
  rw [m3h_adj_rootRLRR_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m3h_adj_rootRLRR_bernstein bb
  positivity

theorem m3h_adj_rootRLR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_adj ((3/4)+(1/4)*u) (0+(1/2)*t) := by
  by_cases h : t ≤ 1/2
  · have hp := m3h_adj_rootRLRL_nonneg u (2*t) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring
  · have hp := m3h_adj_rootRLRR_nonneg u (2*t-1) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring

theorem m3h_adj_rootRL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_adj ((1/2)+(1/2)*u) (0+(1/2)*t) := by
  by_cases h : u ≤ 1/2
  · have hp := m3h_adj_rootRLL_nonneg (2*u) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring
  · have hp := m3h_adj_rootRLR_nonneg (2*u-1) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring

def m3h_adj_rootRR_bernstein (u t : ℝ) : ℝ :=
    (1141945/4194304)*bb u t 0 10 0 6 +
    (1294667/1048576)*bb u t 0 10 1 5 +
    (3246215/1048576)*bb u t 0 10 2 4 +
    (712365/131072)*bb u t 0 10 3 3 +
    (1577335/262144)*bb u t 0 10 4 2 +
    (234027/65536)*bb u t 0 10 5 1 +
    (56041/65536)*bb u t 0 10 6 0 +
    (2667909/1048576)*bb u t 1 9 0 6 +
    (3654559/262144)*bb u t 1 9 1 5 +
    (11362275/262144)*bb u t 1 9 2 4 +
    (2772833/32768)*bb u t 1 9 3 3 +
    (6249947/65536)*bb u t 1 9 4 2 +
    (913871/16384)*bb u t 1 9 5 1 +
    (214301/16384)*bb u t 1 9 6 0 +
    (12845921/1048576)*bb u t 2 8 0 6 +
    (21691627/262144)*bb u t 2 8 1 5 +
    (76794139/262144)*bb u t 2 8 2 4 +
    (19329257/32768)*bb u t 2 8 3 3 +
    (43094071/65536)*bb u t 2 8 4 2 +
    (6173827/16384)*bb u t 2 8 5 1 +
    (1419725/16384)*bb u t 2 8 6 0 +
    (2584211/65536)*bb u t 3 7 0 6 +
    (5097905/16384)*bb u t 3 7 1 5 +
    (19080913/16384)*bb u t 3 7 2 4 +
    (4798315/2048)*bb u t 3 7 3 3 +
    (10516861/4096)*bb u t 3 7 4 2 +
    (1479425/1024)*bb u t 3 7 5 1 +
    (334895/1024)*bb u t 3 7 6 0 +
    (11740805/131072)*bb u t 4 6 0 6 +
    (25335407/32768)*bb u t 4 6 1 5 +
    (96389083/32768)*bb u t 4 6 2 4 +
    (23972785/4096)*bb u t 4 6 3 3 +
    (51699031/8192)*bb u t 4 6 4 2 +
    (7165835/2048)*bb u t 4 6 5 1 +
    (1602305/2048)*bb u t 4 6 6 0 +
    (4699883/32768)*bb u t 5 5 0 6 +
    (10592929/8192)*bb u t 5 5 1 5 +
    (40270549/8192)*bb u t 5 5 2 4 +
    (9886319/1024)*bb u t 5 5 3 3 +
    (21029809/2048)*bb u t 5 5 4 2 +
    (2880973/512)*bb u t 5 5 5 1 +
    (637991/512)*bb u t 5 5 6 0 +
    (5225801/32768)*bb u t 6 4 0 6 +
    (11985035/8192)*bb u t 6 4 1 5 +
    (45233743/8192)*bb u t 6 4 2 4 +
    (10970245/1024)*bb u t 6 4 3 3 +
    (23074711/2048)*bb u t 6 4 4 2 +
    (3131915/512)*bb u t 6 4 5 1 +
    (688145/512)*bb u t 6 4 6 0 +
    (491543/4096)*bb u t 7 3 0 6 +
    (1131917/1024)*bb u t 7 3 1 5 +
    (4233205/1024)*bb u t 7 3 2 4 +
    (1015807/128)*bb u t 7 3 3 3 +
    (2117233/256)*bb u t 7 3 4 2 +
    (285227/64)*bb u t 7 3 5 1 +
    (62255/64)*bb u t 7 3 6 0 +
    (953501/16384)*bb u t 8 2 0 6 +
    (2190679/4096)*bb u t 8 2 1 5 +
    (8118451/4096)*bb u t 8 2 2 4 +
    (1930673/512)*bb u t 8 2 3 3 +
    (3994219/1024)*bb u t 8 2 4 2 +
    (534751/256)*bb u t 8 2 5 1 +
    (116021/256)*bb u t 8 2 6 0 +
    (67197/4096)*bb u t 9 1 0 6 +
    (153607/1024)*bb u t 9 1 1 5 +
    (564507/1024)*bb u t 9 1 2 4 +
    (133237/128)*bb u t 9 1 3 3 +
    (273947/256)*bb u t 9 1 4 2 +
    (36479/64)*bb u t 9 1 5 1 +
    (7869/64)*bb u t 9 1 6 0 +
    (8365/4096)*bb u t 10 0 0 6 +
    (19007/1024)*bb u t 10 0 1 5 +
    (69335/1024)*bb u t 10 0 2 4 +
    (16261/128)*bb u t 10 0 3 3 +
    (33259/256)*bb u t 10 0 4 2 +
    (4407/64)*bb u t 10 0 5 1 +
    (945/64)*bb u t 10 0 6 0

theorem m3h_adj_rootRR_identity (u t : ℝ) :
    g_m3h_adj ((1/2)+(1/2)*u) ((1/2)+(1/2)*t)=m3h_adj_rootRR_bernstein u t := by
  unfold g_m3h_adj m3h_adj_rootRR_bernstein bb
  ring

theorem m3h_adj_rootRR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_adj ((1/2)+(1/2)*u) ((1/2)+(1/2)*t) := by
  rw [m3h_adj_rootRR_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m3h_adj_rootRR_bernstein bb
  positivity

theorem m3h_adj_rootR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_adj ((1/2)+(1/2)*u) (0+1*t) := by
  by_cases h : t ≤ 1/2
  · have hp := m3h_adj_rootRL_nonneg u (2*t) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring
  · have hp := m3h_adj_rootRR_nonneg u (2*t-1) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring

theorem m3h_adj_root_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_adj (0+1*u) (0+1*t) := by
  by_cases h : u ≤ 1/2
  · have hp := m3h_adj_rootL_nonneg (2*u) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring
  · have hp := m3h_adj_rootR_nonneg (2*u-1) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring

theorem m3h_adj_unit_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_adj u t := by simpa using m3h_adj_root_nonneg u t hu hu1 ht ht1

theorem m3h_adj_triangle_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ padj (3/2) 9 u (u*t) := by
  rw [m3h_adj_triangle_identity]
  exact mul_nonneg (sq_nonneg u) (m3h_adj_unit_nonneg u t hu hu1 ht ht1)

theorem m3h_adj_square_nonneg (u v : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ padj (3/2) 9 u v :=
  square_from_triangle (padj (3/2) 9) (padj_symmetry (3/2) 9)
    m3h_adj_triangle_nonneg u v hu hu1 hv hv1

def g_m3h_opp (u t : ℝ) : ℝ :=
  ((11/64))*u^12*t^6 + ((-11/16))*u^10*t^6 + ((-11/16))*u^10*t^4 + ((-27/16))*u^8*t^6 + ((11/4))*u^8*t^4 + ((-27/16))*u^8*t^2 + ((49/8))*u^6*t^4 + ((49/8))*u^6*t^2 + ((-3/2))*u^4*t^4 + ((-5/2))*u^4*t^3 + (8)*u^4*t^2 + ((-5/2))*u^4*t^1 + ((-3/2))*u^4*t^0 + (-2)*u^2*t^2 + (-2)*u^2*t^1 + (-2)*u^2*t^0 + (4)*u^0*t^0

theorem m3h_opp_triangle_identity (u t : ℝ) :
    popp (3/2) 11 u (u*t)=g_m3h_opp u t := by
  unfold popp lo hiC g_m3h_opp
  ring

def m3h_opp_rootL_bernstein (u t : ℝ) : ℝ :=
    4*bb u t 0 12 0 6 +
    24*bb u t 0 12 1 5 +
    60*bb u t 0 12 2 4 +
    80*bb u t 0 12 3 3 +
    60*bb u t 0 12 4 2 +
    24*bb u t 0 12 5 1 +
    4*bb u t 0 12 6 0 +
    48*bb u t 1 11 0 6 +
    288*bb u t 1 11 1 5 +
    720*bb u t 1 11 2 4 +
    960*bb u t 1 11 3 3 +
    720*bb u t 1 11 4 2 +
    288*bb u t 1 11 5 1 +
    48*bb u t 1 11 6 0 +
    (527/2)*bb u t 2 10 0 6 +
    (3161/2)*bb u t 2 10 1 5 +
    (7899/2)*bb u t 2 10 2 4 +
    5263*bb u t 2 10 3 3 +
    (7889/2)*bb u t 2 10 4 2 +
    (3153/2)*bb u t 2 10 5 1 +
    (525/2)*bb u t 2 10 6 0 +
    875*bb u t 3 9 0 6 +
    5245*bb u t 3 9 1 5 +
    13095*bb u t 3 9 2 4 +
    17430*bb u t 3 9 3 3 +
    13045*bb u t 3 9 4 2 +
    5205*bb u t 3 9 5 1 +
    865*bb u t 3 9 6 0 +
    (62637/32)*bb u t 4 8 0 6 +
    (375097/32)*bb u t 4 8 1 5 +
    (467613/16)*bb u t 4 8 2 4 +
    (1242669/32)*bb u t 4 8 3 3 +
    (928063/32)*bb u t 4 8 4 2 +
    (23085/2)*bb u t 4 8 5 1 +
    (3825/2)*bb u t 4 8 6 0 +
    (12429/4)*bb u t 5 7 0 6 +
    (74329/4)*bb u t 5 7 1 5 +
    (92493/2)*bb u t 5 7 2 4 +
    (245229/4)*bb u t 5 7 3 3 +
    (182623/4)*bb u t 5 7 4 2 +
    18108*bb u t 5 7 5 1 +
    2988*bb u t 5 7 6 0 +
    (28707/8)*bb u t 6 6 0 6 +
    (171367/8)*bb u t 6 6 1 5 +
    (27232177/512)*bb u t 6 6 2 4 +
    (8999137/128)*bb u t 6 6 3 3 +
    (26711447/512)*bb u t 6 6 4 2 +
    (5274003/256)*bb u t 6 6 5 1 +
    (865585/256)*bb u t 6 6 6 0 +
    (12147/4)*bb u t 7 5 0 6 +
    (72343/4)*bb u t 7 5 1 5 +
    (11463699/256)*bb u t 7 5 2 4 +
    (3775299/64)*bb u t 7 5 3 3 +
    (11158597/256)*bb u t 7 5 4 2 +
    (2191545/128)*bb u t 7 5 5 1 +
    (357267/128)*bb u t 7 5 6 0 +
    (29895/16)*bb u t 8 4 0 6 +
    (177515/16)*bb u t 8 4 1 5 +
    (112141533/4096)*bb u t 8 4 2 4 +
    (36786333/1024)*bb u t 8 4 3 3 +
    (54103721/2048)*bb u t 8 4 4 2 +
    (10561135/1024)*bb u t 8 4 5 1 +
    (3415795/2048)*bb u t 8 4 6 0 +
    (3259/4)*bb u t 9 3 0 6 +
    (19279/4)*bb u t 9 3 1 5 +
    (12131725/1024)*bb u t 9 3 2 4 +
    (3962445/256)*bb u t 9 3 3 3 +
    (5797649/512)*bb u t 9 3 4 2 +
    (1124215/256)*bb u t 9 3 5 1 +
    (360355/512)*bb u t 9 3 6 0 +
    (1911/8)*bb u t 10 2 0 6 +
    (11251/8)*bb u t 10 2 1 5 +
    (7048491/2048)*bb u t 10 2 2 4 +
    (2291691/512)*bb u t 10 2 3 3 +
    (53370885/16384)*bb u t 10 2 4 2 +
    (10281637/8192)*bb u t 10 2 5 1 +
    (1633117/8192)*bb u t 10 2 6 0 +
    (169/4)*bb u t 11 1 0 6 +
    (989/4)*bb u t 11 1 1 5 +
    (616497/1024)*bb u t 11 1 2 4 +
    (199537/256)*bb u t 11 1 3 3 +
    (4625637/8192)*bb u t 11 1 4 2 +
    (886469/4096)*bb u t 11 1 5 1 +
    (139821/4096)*bb u t 11 1 6 0 +
    (109/32)*bb u t 12 0 0 6 +
    (633/32)*bb u t 12 0 1 5 +
    (196205/4096)*bb u t 12 0 2 4 +
    (63245/1024)*bb u t 12 0 3 3 +
    (730877/16384)*bb u t 12 0 4 2 +
    (139821/8192)*bb u t 12 0 5 1 +
    (704555/262144)*bb u t 12 0 6 0

theorem m3h_opp_rootL_identity (u t : ℝ) :
    g_m3h_opp (0+(1/2)*u) (0+1*t)=m3h_opp_rootL_bernstein u t := by
  unfold g_m3h_opp m3h_opp_rootL_bernstein bb
  ring

theorem m3h_opp_rootL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_opp (0+(1/2)*u) (0+1*t) := by
  rw [m3h_opp_rootL_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m3h_opp_rootL_bernstein bb
  positivity

def m3h_opp_rootRLL_bernstein (u t : ℝ) : ℝ :=
    (109/32)*bb u t 0 12 0 6 +
    (1287/64)*bb u t 0 12 1 5 +
    (810605/16384)*bb u t 0 12 2 4 +
    (265885/4096)*bb u t 0 12 3 3 +
    (12553637/262144)*bb u t 0 12 4 2 +
    (2467941/131072)*bb u t 0 12 5 1 +
    (51699163/16777216)*bb u t 0 12 6 0 +
    (643/16)*bb u t 1 11 0 6 +
    (7577/32)*bb u t 1 11 1 5 +
    (1191017/2048)*bb u t 1 11 2 4 +
    (390077/512)*bb u t 1 11 3 3 +
    (147146021/262144)*bb u t 1 11 4 2 +
    (28895013/131072)*bb u t 1 11 5 1 +
    (302356779/8388608)*bb u t 1 11 6 0 +
    (13887/64)*bb u t 2 10 0 6 +
    (163277/128)*bb u t 2 10 1 5 +
    (51233407/16384)*bb u t 2 10 2 4 +
    (16752967/4096)*bb u t 2 10 3 3 +
    (3155604197/1048576)*bb u t 2 10 4 2 +
    (619001829/524288)*bb u t 2 10 5 1 +
    (6471921675/33554432)*bb u t 2 10 6 0 +
    (45367/64)*bb u t 3 9 0 6 +
    (532069/128)*bb u t 3 9 1 5 +
    (166606785/16384)*bb u t 3 9 2 4 +
    (54386825/4096)*bb u t 3 9 3 3 +
    (5115327073/524288)*bb u t 3 9 4 2 +
    (1002443745/262144)*bb u t 3 9 5 1 +
    (20949374111/33554432)*bb u t 3 9 6 0 +
    (798861/512)*bb u t 4 8 0 6 +
    (9342727/1024)*bb u t 4 8 1 5 +
    (2918794019/131072)*bb u t 4 8 2 4 +
    (951089339/32768)*bb u t 4 8 3 3 +
    (44667753519/2097152)*bb u t 4 8 4 2 +
    (8746227311/1048576)*bb u t 4 8 5 1 +
    (365454421941/268435456)*bb u t 4 8 6 0 +
    (155985/64)*bb u t 5 7 0 6 +
    (1818451/128)*bb u t 5 7 1 5 +
    (2266691621/65536)*bb u t 5 7 2 4 +
    (737189381/16384)*bb u t 5 7 3 3 +
    (69154309795/2097152)*bb u t 5 7 4 2 +
    (13532408867/1048576)*bb u t 5 7 5 1 +
    (141376384619/67108864)*bb u t 5 7 6 0 +
    (354543/128)*bb u t 6 6 0 6 +
    (4118317/256)*bb u t 6 6 1 5 +
    (10238168745/262144)*bb u t 6 6 2 4 +
    (3322972905/65536)*bb u t 6 6 3 3 +
    (311337635553/8388608)*bb u t 6 6 4 2 +
    (60903098977/4194304)*bb u t 6 6 5 1 +
    (636688093517/268435456)*bb u t 6 6 6 0 +
    (147645/64)*bb u t 7 5 0 6 +
    (1707991/128)*bb u t 7 5 1 5 +
    (8465670119/262144)*bb u t 7 5 2 4 +
    (2741760359/65536)*bb u t 7 5 3 3 +
    (2004623885/65536)*bb u t 7 5 4 2 +
    (196077683/16384)*bb u t 7 5 5 1 +
    (525474017291/268435456)*bb u t 7 5 6 0 +
    (357663/256)*bb u t 8 4 0 6 +
    (4118141/512)*bb u t 8 4 1 5 +
    (81361299493/4194304)*bb u t 8 4 2 4 +
    (26290039333/1048576)*bb u t 8 4 3 3 +
    (1228990708873/67108864)*bb u t 8 4 4 2 +
    (240553702217/33554432)*bb u t 8 4 5 1 +
    (5048062342261/4294967296)*bb u t 8 4 6 0 +
    (38387/64)*bb u t 9 3 0 6 +
    (439609/128)*bb u t 9 3 1 5 +
    (8651098925/1048576)*bb u t 9 3 2 4 +
    (2788599085/262144)*bb u t 9 3 3 3 +
    (521039730029/67108864)*bb u t 9 3 4 2 +
    (102109096045/33554432)*bb u t 9 3 5 1 +
    (1075149847039/2147483648)*bb u t 9 3 6 0 +
    (22169/128)*bb u t 10 2 0 6 +
    (252299/256)*bb u t 10 2 1 5 +
    (4942831351/2097152)*bb u t 10 2 2 4 +
    (1589136631/524288)*bb u t 10 2 3 3 +
    (593572288217/268435456)*bb u t 10 2 4 2 +
    (116568778969/134217728)*bb u t 10 2 5 1 +
    (1233620287115/8589934592)*bb u t 10 2 6 0 +
    (483/16)*bb u t 11 1 0 6 +
    (5457/32)*bb u t 11 1 1 5 +
    (425446449/1048576)*bb u t 11 1 2 4 +
    (136401969/262144)*bb u t 11 1 3 3 +
    (50945974707/134217728)*bb u t 11 1 4 2 +
    (10037854131/67108864)*bb u t 11 1 5 1 +
    (213958169931/8589934592)*bb u t 11 1 6 0 +
    (1229/512)*bb u t 12 0 0 6 +
    (13767/1024)*bb u t 12 0 1 5 +
    (133369125/4194304)*bb u t 12 0 2 4 +
    (42631205/1048576)*bb u t 12 0 3 3 +
    (7965432573/268435456)*bb u t 12 0 4 2 +
    (1577006589/134217728)*bb u t 12 0 5 1 +
    (135752561563/68719476736)*bb u t 12 0 6 0

theorem m3h_opp_rootRLL_identity (u t : ℝ) :
    g_m3h_opp ((1/2)+(1/4)*u) (0+(1/2)*t)=m3h_opp_rootRLL_bernstein u t := by
  unfold g_m3h_opp m3h_opp_rootRLL_bernstein bb
  ring

theorem m3h_opp_rootRLL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_opp ((1/2)+(1/4)*u) (0+(1/2)*t) := by
  rw [m3h_opp_rootRLL_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m3h_opp_rootRLL_bernstein bb
  positivity

def m3h_opp_rootRLRLL_bernstein (u t : ℝ) : ℝ :=
    (1229/512)*bb u t 0 12 0 6 +
    (28515/2048)*bb u t 0 12 1 5 +
    (566336805/16777216)*bb u t 0 12 2 4 +
    (183657125/4194304)*bb u t 0 12 3 3 +
    (137674555773/4294967296)*bb u t 0 12 4 2 +
    (26969730429/2147483648)*bb u t 0 12 5 1 +
    (9050170387099/4398046511104)*bb u t 0 12 6 0 +
    (7197/256)*bb u t 1 11 0 6 +
    (166611/1024)*bb u t 1 11 1 5 +
    (825675399/2097152)*bb u t 1 11 2 4 +
    (267334119/524288)*bb u t 1 11 3 3 +
    (1601281097751/4294967296)*bb u t 1 11 4 2 +
    (313439789079/2147483648)*bb u t 1 11 5 1 +
    (52574765795421/2199023255552)*bb u t 1 11 6 0 +
    (154327/1024)*bb u t 2 10 0 6 +
    (3564025/4096)*bb u t 2 10 1 5 +
    (35250763041/16777216)*bb u t 2 10 2 4 +
    (11393804641/4194304)*bb u t 2 10 3 3 +
    (34079370155965/17179869184)*bb u t 2 10 4 2 +
    (6665418606525/8589934592)*bb u t 2 10 5 1 +
    (1117730230270419/8796093022208)*bb u t 2 10 6 0 +
    (500681/1024)*bb u t 3 9 0 6 +
    (11532199/4096)*bb u t 3 9 1 5 +
    (113802141975/16777216)*bb u t 3 9 2 4 +
    (36714818775/4194304)*bb u t 3 9 3 3 +
    (54831621447161/8589934592)*bb u t 3 9 4 2 +
    (10715205985785/4294967296)*bb u t 3 9 5 1 +
    (3592879195866545/8796093022208)*bb u t 3 9 6 0 +
    (8757789/8192)*bb u t 4 8 0 6 +
    (201136531/32768)*bb u t 4 8 1 5 +
    (1979917199079/134217728)*bb u t 4 8 2 4 +
    (637463111079/33554432)*bb u t 4 8 3 3 +
    (475294697036743/34359738368)*bb u t 4 8 4 2 +
    (92800104824775/17179869184)*bb u t 4 8 5 1 +
    (62221825411441605/70368744177664)*bb u t 4 8 6 0 +
    (1699209/1024)*bb u t 5 7 0 6 +
    (38901607/4096)*bb u t 5 7 1 5 +
    (1527549394821/67108864)*bb u t 5 7 2 4 +
    (490722242181/16777216)*bb u t 5 7 3 3 +
    (730576808021657/34359738368)*bb u t 5 7 4 2 +
    (142510809638553/17179869184)*bb u t 5 7 5 1 +
    (23885161758533133/17592186044416)*bb u t 5 7 6 0 +
    (3839199/2048)*bb u t 6 6 0 6 +
    (87588529/8192)*bb u t 6 6 1 5 +
    (6857951972039/268435456)*bb u t 6 6 2 4 +
    (2197704924359/67108864)*bb u t 6 6 3 3 +
    (3266080399495529/137438953472)*bb u t 6 6 4 2 +
    (636477366524265/68719476736)*bb u t 6 6 5 1 +
    (106669068661118677/70368744177664)*bb u t 6 6 6 0 +
    (1590009/1024)*bb u t 7 5 0 6 +
    (36135415/4096)*bb u t 7 5 1 5 +
    (5639726921445/268435456)*bb u t 7 5 2 4 +
    (1802407932645/67108864)*bb u t 7 5 3 3 +
    (668347062109973/34359738368)*bb u t 7 5 4 2 +
    (130108829957397/17179869184)*bb u t 7 5 5 1 +
    (87223383684424245/70368744177664)*bb u t 7 5 6 0 +
    (3832719/4096)*bb u t 8 4 0 6 +
    (86732801/16384)*bb u t 8 4 1 5 +
    (53944931080293/4294967296)*bb u t 8 4 2 4 +
    (17188223445093/1073741824)*bb u t 8 4 3 3 +
    (12719548854131425/1099511627776)*bb u t 8 4 4 2 +
    (2473406006413025/549755813888)*bb u t 8 4 5 1 +
    (829174012982208725/1125899906842624)*bb u t 8 4 6 0 +
    (409603/1024)*bb u t 9 3 0 6 +
    (9225037/4096)*bb u t 9 3 1 5 +
    (5713765477405/1073741824)*bb u t 9 3 2 4 +
    (1814378085405/268435456)*bb u t 9 3 3 3 +
    (5357757976275679/1099511627776)*bb u t 9 3 4 2 +
    (1040616800000735/549755813888)*bb u t 9 3 5 1 +
    (174469234158519625/562949953421312)*bb u t 9 3 6 0 +
    (235737/2048)*bb u t 10 2 0 6 +
    (5280919/8192)*bb u t 10 2 1 5 +
    (3255505074471/2147483648)*bb u t 10 2 2 4 +
    (1029807221031/536870912)*bb u t 10 2 3 3 +
    (6065493306921201/4398046511104)*bb u t 10 2 4 2 +
    (1176565518790897/2199023255552)*bb u t 10 2 5 1 +
    (197341582348018099/2251799813685248)*bb u t 10 2 6 0 +
    (10247/512)*bb u t 11 1 0 6 +
    (228169/2048)*bb u t 11 1 1 5 +
    (279814531401/1073741824)*bb u t 11 1 2 4 +
    (88126196041/268435456)*bb u t 11 1 3 3 +
    (517464961319967/2199023255552)*bb u t 11 1 4 2 +
    (100235679032351/1099511627776)*bb u t 11 1 5 1 +
    (33644428916208165/2251799813685248)*bb u t 11 1 6 0 +
    (13021/8192)*bb u t 12 0 0 6 +
    (287955/32768)*bb u t 12 0 1 5 +
    (87742896677/4294967296)*bb u t 12 0 2 4 +
    (27494986277/1073741824)*bb u t 12 0 3 3 +
    (80438996589221/4398046511104)*bb u t 12 0 4 2 +
    (15557377067685/2199023255552)*bb u t 12 0 5 1 +
    (20905104309309035/18014398509481984)*bb u t 12 0 6 0

theorem m3h_opp_rootRLRLL_identity (u t : ℝ) :
    g_m3h_opp ((3/4)+(1/8)*u) (0+(1/4)*t)=m3h_opp_rootRLRLL_bernstein u t := by
  unfold g_m3h_opp m3h_opp_rootRLRLL_bernstein bb
  ring

theorem m3h_opp_rootRLRLL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_opp ((3/4)+(1/8)*u) (0+(1/4)*t) := by
  rw [m3h_opp_rootRLRLL_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m3h_opp_rootRLRLL_bernstein bb
  positivity

def m3h_opp_rootRLRLRL_bernstein (u t : ℝ) : ℝ :=
    (13021/8192)*bb u t 0 12 0 6 +
    (600459/65536)*bb u t 0 12 1 5 +
    (378858396197/17179869184)*bb u t 0 12 2 4 +
    (121864373797/4294967296)*bb u t 0 12 3 3 +
    (1448735345984165/70368744177664)*bb u t 0 12 4 2 +
    (281108237419173/35184372088832)*bb u t 0 12 5 1 +
    (1494077390666088043/1152921504606846976)*bb u t 0 12 6 0 +
    (18569/1024)*bb u t 1 11 0 6 +
    (853183/8192)*bb u t 1 11 1 5 +
    (1072861754261/4294967296)*bb u t 1 11 2 4 +
    (343959251861/1073741824)*bb u t 1 11 3 3 +
    (8153104904096669/35184372088832)*bb u t 1 11 4 2 +
    (1577681977445277/17592186044416)*bb u t 1 11 5 1 +
    (522852495889769799/36028797018963968)*bb u t 1 11 6 0 +
    (193387/2048)*bb u t 2 10 0 6 +
    (8848365/16384)*bb u t 2 10 1 5 +
    (11081742523311/8589934592)*bb u t 2 10 2 4 +
    (3539187827631/2147483648)*bb u t 2 10 3 3 +
    (83593504654722501/70368744177664)*bb u t 2 10 4 2 +
    (16124198479070661/35184372088832)*bb u t 2 10 5 1 +
    (666119722654870725/9007199254740992)*bb u t 2 10 6 0 +
    (303707/1024)*bb u t 3 9 0 6 +
    (13828861/8192)*bb u t 3 9 1 5 +
    (17237829518405/4294967296)*bb u t 3 9 2 4 +
    (5480485743685/1073741824)*bb u t 3 9 3 3 +
    (16112734212736519/4398046511104)*bb u t 3 9 4 2 +
    (3096156512450055/2199023255552)*bb u t 3 9 5 1 +
    (127489154925395321/562949953421312)*bb u t 3 9 6 0 +
    (2561463/4096)*bb u t 4 8 0 6 +
    (115973249/32768)*bb u t 4 8 1 5 +
    (143758786930213/17179869184)*bb u t 4 8 2 4 +
    (45460789341733/4294967296)*bb u t 4 8 3 3 +
    (8311347092513277/1099511627776)*bb u t 4 8 4 2 +
    (1589749934177533/549755813888)*bb u t 4 8 5 1 +
    (130401100439799261/281474976710656)*bb u t 4 8 6 0 +
    (954003/1024)*bb u t 5 7 0 6 +
    (42904453/8192)*bb u t 5 7 1 5 +
    (3301865379599/268435456)*bb u t 5 7 2 4 +
    (1037372150159/67108864)*bb u t 5 7 3 3 +
    (188487430289473/17179869184)*bb u t 5 7 4 2 +
    (35848937859393/8589934592)*bb u t 5 7 5 1 +
    (2926058597268679/4398046511104)*bb u t 5 7 6 0 +
    (2056971/2048)*bb u t 6 6 0 6 +
    (91763917/16384)*bb u t 6 6 1 5 +
    (1751186548167/134217728)*bb u t 6 6 2 4 +
    (545773124967/33554432)*bb u t 6 6 3 3 +
    (49200066335483/4294967296)*bb u t 6 6 4 2 +
    (9290507319163/2147483648)*bb u t 6 6 5 1 +
    (753535719444067/1099511627776)*bb u t 6 6 6 0 +
    (807213/1024)*bb u t 7 5 0 6 +
    (35656123/8192)*bb u t 7 5 1 5 +
    (84197143207/8388608)*bb u t 7 5 2 4 +
    (25974379987/2097152)*bb u t 7 5 3 3 +
    (2318256223837/268435456)*bb u t 7 5 4 2 +
    (433660969437/134217728)*bb u t 7 5 5 1 +
    (34880110755781/68719476736)*bb u t 7 5 6 0 +
    (3654621/8192)*bb u t 8 4 0 6 +
    (159443083/65536)*bb u t 8 4 1 5 +
    (5806931527/1048576)*bb u t 8 4 2 4 +
    (28282117387/4194304)*bb u t 8 4 3 3 +
    (155668717749/33554432)*bb u t 8 4 4 2 +
    (28747763441/16777216)*bb u t 8 4 5 1 +
    (18283260501381/68719476736)*bb u t 8 4 6 0 +
    (45323/256)*bb u t 9 3 0 6 +
    (1946029/2048)*bb u t 9 3 1 5 +
    (34832315/16384)*bb u t 9 3 2 4 +
    (333159245/131072)*bb u t 9 3 3 3 +
    (3599074487/2097152)*bb u t 9 3 4 2 +
    (652349055/1048576)*bb u t 9 3 5 1 +
    (203857870139/2147483648)*bb u t 9 3 6 0 +
    (2981/64)*bb u t 10 2 0 6 +
    (125295/512)*bb u t 10 2 1 5 +
    (17517669/32768)*bb u t 10 2 2 4 +
    (20397621/32768)*bb u t 10 2 3 3 +
    (1713230271/4194304)*bb u t 10 2 4 2 +
    (301457151/2097152)*bb u t 10 2 5 1 +
    (11439330645/536870912)*bb u t 10 2 6 0 +
    (29/4)*bb u t 11 1 0 6 +
    (1183/32)*bb u t 11 1 1 5 +
    (159643/2048)*bb u t 11 1 2 4 +
    (178297/2048)*bb u t 11 1 3 3 +
    (14268193/262144)*bb u t 11 1 4 2 +
    (2377569/131072)*bb u t 11 1 5 1 +
    (85148781/33554432)*bb u t 11 1 6 0 +
    (1/2)*bb u t 12 0 0 6 +
    (39/16)*bb u t 12 0 1 5 +
    (4967/1024)*bb u t 12 0 2 4 +
    (5143/1024)*bb u t 12 0 3 3 +
    (186155/65536)*bb u t 12 0 4 2 +
    (27147/32768)*bb u t 12 0 5 1 +
    (1632883/16777216)*bb u t 12 0 6 0

theorem m3h_opp_rootRLRLRL_identity (u t : ℝ) :
    g_m3h_opp ((7/8)+(1/8)*u) (0+(1/8)*t)=m3h_opp_rootRLRLRL_bernstein u t := by
  unfold g_m3h_opp m3h_opp_rootRLRLRL_bernstein bb
  ring

theorem m3h_opp_rootRLRLRL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_opp ((7/8)+(1/8)*u) (0+(1/8)*t) := by
  rw [m3h_opp_rootRLRLRL_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m3h_opp_rootRLRLRL_bernstein bb
  positivity

def m3h_opp_rootRLRLRRL_bernstein (u t : ℝ) : ℝ :=
    (1494077390666088043/1152921504606846976)*bb u t 0 12 0 6 +
    (2179393491060398913/288230376151711744)*bb u t 0 12 1 5 +
    (5316794027763808325/288230376151711744)*bb u t 0 12 2 4 +
    (867941064843749399/36028797018963968)*bb u t 0 12 3 3 +
    (1280284859361462341/72057594037927936)*bb u t 0 12 4 2 +
    (126438329397164865/18014398509481984)*bb u t 0 12 5 1 +
    (20905104309309035/18014398509481984)*bb u t 0 12 6 0 +
    (8665052139116422521/576460752303423488)*bb u t 1 11 0 6 +
    (12624454994919817323/144115188075855872)*bb u t 1 11 1 5 +
    (30768386637495233047/144115188075855872)*bb u t 1 11 2 4 +
    (5019215643797545821/18014398509481984)*bb u t 1 11 3 3 +
    (7400635919401075223/36028797018963968)*bb u t 1 11 4 2 +
    (730795720418979947/9007199254740992)*bb u t 1 11 5 1 +
    (120857080951364985/9007199254740992)*bb u t 1 11 6 0 +
    (183958255418492116443/2305843009213693952)*bb u t 2 10 0 6 +
    (267668294462704568721/576460752303423488)*bb u t 2 10 1 5 +
    (651677564687502755797/576460752303423488)*bb u t 2 10 2 4 +
    (106226053630397427015/72057594037927936)*bb u t 2 10 3 3 +
    (156556054508409925589/144115188075855872)*bb u t 2 10 4 2 +
    (15458038887354685841/36028797018963968)*bb u t 2 10 5 1 +
    (2557117692317378011/36028797018963968)*bb u t 2 10 6 0 +
    (590662113249494590277/2305843009213693952)*bb u t 3 9 0 6 +
    (858231574966698641871/576460752303423488)*bb u t 3 9 1 5 +
    (2087109411071162589451/576460752303423488)*bb u t 3 9 2 4 +
    (339925510706836529241/72057594037927936)*bb u t 3 9 3 3 +
    (500743704776510583051/144115188075855872)*bb u t 3 9 4 2 +
    (49437992825107556815/36028797018963968)*bb u t 3 9 5 1 +
    (8180836339890762565/36028797018963968)*bb u t 3 9 6 0 +
    (10221082100156057825733/18446744073709551616)*bb u t 4 8 0 6 +
    (14828412624444104791375/4611686018427387904)*bb u t 4 8 1 5 +
    (36016025362030736755339/4611686018427387904)*bb u t 4 8 2 4 +
    (5860622557137231976665/576460752303423488)*bb u t 4 8 3 3 +
    (8628868303312960531083/1152921504606846976)*bb u t 4 8 4 2 +
    (851851283673435018575/288230376151711744)*bb u t 4 8 5 1 +
    (141014803410419782085/288230376151711744)*bb u t 4 8 6 0 +
    (3921972871056951767801/4611686018427387904)*bb u t 5 7 0 6 +
    (5680299911264372656363/1152921504606846976)*bb u t 5 7 1 5 +
    (13777851395478691398807/1152921504606846976)*bb u t 5 7 2 4 +
    (2239769205662537242333/144115188075855872)*bb u t 5 7 3 3 +
    (3295906546787693522071/288230376151711744)*bb u t 5 7 4 2 +
    (325352341904311851243/72057594037927936)*bb u t 5 7 5 1 +
    (53882313122184854265/72057594037927936)*bb u t 5 7 6 0 +
    (17515703266386659692253/18446744073709551616)*bb u t 6 6 0 6 +
    (25321516983256672623767/4611686018427387904)*bb u t 6 6 1 5 +
    (61326689640216085841651/4611686018427387904)*bb u t 6 6 2 4 +
    (9958722629162602955345/576460752303423488)*bb u t 6 6 3 3 +
    (14645938923244428496627/1152921504606846976)*bb u t 6 6 4 2 +
    (1445675146880265890967/288230376151711744)*bb u t 6 6 5 1 +
    (239544591885187938013/288230376151711744)*bb u t 6 6 6 0 +
    (14330346676274997631145/18446744073709551616)*bb u t 7 5 0 6 +
    (20674202066378700458491/4611686018427387904)*bb u t 7 5 1 5 +
    (49988310816086188642791/4611686018427387904)*bb u t 7 5 2 4 +
    (8107860121175448296269/576460752303423488)*bb u t 7 5 3 3 +
    (11916228374424383042023/1152921504606846976)*bb u t 7 5 4 2 +
    (1176178255672498145787/288230376151711744)*bb u t 7 5 5 1 +
    (195006874154694146217/288230376151711744)*bb u t 7 5 6 0 +
    (136384608480671256968869/295147905179352825856)*bb u t 8 4 0 6 +
    (196312009843382981647343/73786976294838206464)*bb u t 8 4 1 5 +
    (473788182061463726635947/73786976294838206464)*bb u t 8 4 2 4 +
    (76744633919201461627193/9223372036854775808)*bb u t 8 4 3 3 +
    (112712566482423714302891/18446744073709551616)*bb u t 8 4 4 2 +
    (11124876165969306647535/4611686018427387904)*bb u t 8 4 5 1 +
    (1845771953688234217125/4611686018427387904)*bb u t 8 4 6 0 +
    (28750468516952066159125/147573952589676412928)*bb u t 9 3 0 6 +
    (41277823007846049162815/36893488147419103232)*bb u t 9 3 1 5 +
    (99415411659723048445755/36893488147419103232)*bb u t 9 3 2 4 +
    (16079571979312444531305/4611686018427387904)*bb u t 9 3 3 3 +
    (23597060362179595927355/9223372036854775808)*bb u t 9 3 4 2 +
    (2329048884283127895615/2305843009213693952)*bb u t 9 3 5 1 +
    (386742259361240820245/2305843009213693952)*bb u t 9 3 6 0 +
    (32608011214992271689755/590295810358705651712)*bb u t 10 2 0 6 +
    (46681400374963067930705/147573952589676412928)*bb u t 10 2 1 5 +
    (112166234559492961837461/147573952589676412928)*bb u t 10 2 2 4 +
    (18111576572870982443143/18446744073709551616)*bb u t 10 2 3 3 +
    (26555785509020237441429/36893488147419103232)*bb u t 10 2 4 2 +
    (2621133640703331637329/9223372036854775808)*bb u t 10 2 5 1 +
    (435670516682537447451/9223372036854775808)*bb u t 10 2 6 0 +
    (5580241324840208344041/590295810358705651712)*bb u t 11 1 0 6 +
    (7962462579887689632699/147573952589676412928)*bb u t 11 1 1 5 +
    (19081066286561552255655/147573952589676412928)*bb u t 11 1 2 4 +
    (3075158028180870415245/18446744073709551616)*bb u t 11 1 3 3 +
    (4504442528880662461095/36893488147419103232)*bb u t 11 1 4 2 +
    (444625748907851148219/9223372036854775808)*bb u t 11 1 5 1 +
    (73989609595304563689/9223372036854775808)*bb u t 11 1 6 0 +
    (3484879953658321101259/4722366482869645213696)*bb u t 12 0 0 6 +
    (4953873003788351055201/1180591620717411303424)*bb u t 12 0 1 5 +
    (11834727647700077083365/1180591620717411303424)*bb u t 12 0 2 4 +
    (1903118244785879329015/147573952589676412928)*bb u t 12 0 3 3 +
    (2784512211258880211685/295147905179352825856)*bb u t 12 0 4 2 +
    (274880656594146731361/73786976294838206464)*bb u t 12 0 5 1 +
    (45806699026455273931/73786976294838206464)*bb u t 12 0 6 0

theorem m3h_opp_rootRLRLRRL_identity (u t : ℝ) :
    g_m3h_opp ((7/8)+(1/16)*u) ((1/8)+(1/8)*t)=m3h_opp_rootRLRLRRL_bernstein u t := by
  unfold g_m3h_opp m3h_opp_rootRLRLRRL_bernstein bb
  ring

theorem m3h_opp_rootRLRLRRL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_opp ((7/8)+(1/16)*u) ((1/8)+(1/8)*t) := by
  rw [m3h_opp_rootRLRLRRL_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m3h_opp_rootRLRLRRL_bernstein bb
  positivity

def m3h_opp_rootRLRLRRRL_bernstein (u t : ℝ) : ℝ :=
    (3484879953658321101259/4722366482869645213696)*bb u t 0 12 0 6 +
    (20362385868551665414179/4722366482869645213696)*bb u t 0 12 1 5 +
    (198689569971442145956365/18889465931478580854784)*bb u t 0 12 2 4 +
    (129526986355262459023885/9444732965739290427392)*bb u t 0 12 3 3 +
    (761713129880797207700085/75557863725914323419136)*bb u t 0 12 4 2 +
    (299369243221336077105939/75557863725914323419136)*bb u t 0 12 5 1 +
    (196615252532620783909651/302231454903657293676544)*bb u t 0 12 6 0 +
    (609299817016844369967/73786976294838206464)*bb u t 1 11 0 6 +
    (3552688558919873993127/73786976294838206464)*bb u t 1 11 1 5 +
    (34598946662215413878985/295147905179352825856)*bb u t 1 11 2 4 +
    (22516199658877033334985/147573952589676412928)*bb u t 1 11 3 3 +
    (132213178066168687406865/1180591620717411303424)*bb u t 1 11 4 2 +
    (51898394977286834482647/1180591620717411303424)*bb u t 1 11 5 1 +
    (34052985062393094700503/4722366482869645213696)*bb u t 1 11 6 0 +
    (388183445925504444725/9223372036854775808)*bb u t 2 10 0 6 +
    (2257832610978059610205/9223372036854775808)*bb u t 2 10 1 5 +
    (21938623710225614178931/36893488147419103232)*bb u t 2 10 2 4 +
    (14248003138816069747187/18446744073709551616)*bb u t 2 10 3 3 +
    (83514934146414954996619/147573952589676412928)*bb u t 2 10 4 2 +
    (32734764433024704410221/147573952589676412928)*bb u t 2 10 5 1 +
    (21454985514162594495341/590295810358705651712)*bb u t 2 10 6 0 +
    (37196703404307605345/288230376151711744)*bb u t 3 9 0 6 +
    (215718048421929334505/288230376151711744)*bb u t 3 9 1 5 +
    (2090379433157496657575/1152921504606846976)*bb u t 3 9 2 4 +
    (1354274626793106104615/576460752303423488)*bb u t 3 9 3 3 +
    (7921232456000127406175/4611686018427387904)*bb u t 3 9 4 2 +
    (3099383382283496947385/4611686018427387904)*bb u t 3 9 5 1 +
    (2028686556366937248185/18446744073709551616)*bb u t 3 9 6 0 +
    (19078382296394718109/72057594037927936)*bb u t 4 8 0 6 +
    (110251870256840375173/72057594037927936)*bb u t 4 8 1 5 +
    (1064859480961071081163/288230376151711744)*bb u t 4 8 2 4 +
    (687822445049424186827/144115188075855872)*bb u t 4 8 3 3 +
    (4012638831641332170787/1152921504606846976)*bb u t 4 8 4 2 +
    (1566665127700016365333/1152921504606846976)*bb u t 4 8 5 1 +
    (1023774750014272938261/4611686018427387904)*bb u t 4 8 6 0 +
    (215132500078327375/562949953421312)*bb u t 5 7 0 6 +
    (1237811231817342919/562949953421312)*bb u t 5 7 1 5 +
    (11906446837848497833/2251799813685248)*bb u t 5 7 2 4 +
    (7662049014233967017/1125899906842624)*bb u t 5 7 3 3 +
    (44552970699149093617/9007199254740992)*bb u t 5 7 4 2 +
    (17347727692431904759/9007199254740992)*bb u t 5 7 5 1 +
    (11312883110352873975/36028797018963968)*bb u t 5 7 6 0 +
    (27926286820779347/70368744177664)*bb u t 6 6 0 6 +
    (159795215112348907/70368744177664)*bb u t 6 6 1 5 +
    (1529050588719042501/281474976710656)*bb u t 6 6 2 4 +
    (979261543644872901/140737488355328)*bb u t 6 6 3 3 +
    (5670067375407555309/1125899906842624)*bb u t 6 6 4 2 +
    (2199972193203434587/1125899906842624)*bb u t 6 6 5 1 +
    (1430790240493118043/4503599627370496)*bb u t 6 6 6 0 +
    (654542656729453/2199023255552)*bb u t 7 5 0 6 +
    (3718409786286037/2199023255552)*bb u t 7 5 1 5 +
    (35335876128868219/8796093022208)*bb u t 7 5 2 4 +
    (22485659323248251/4398046511104)*bb u t 7 5 3 3 +
    (129452316168201811/35184372088832)*bb u t 7 5 4 2 +
    (49986103619001445/35184372088832)*bb u t 7 5 5 1 +
    (32389714655379045/140737488355328)*bb u t 7 5 6 0 +
    (174969050632293/1099511627776)*bb u t 8 4 0 6 +
    (984272826583949/1099511627776)*bb u t 8 4 1 5 +
    (9264489005391171/4398046511104)*bb u t 8 4 2 4 +
    (5842421523514691/2199023255552)*bb u t 8 4 3 3 +
    (33362170672389979/17592186044416)*bb u t 8 4 4 2 +
    (12793240110634909/17592186044416)*bb u t 8 4 5 1 +
    (8245380250085277/70368744177664)*bb u t 8 4 6 0 +
    (1007136790339/17179869184)*bb u t 9 3 0 6 +
    (5585825941851/17179869184)*bb u t 9 3 1 5 +
    (51839163808853/68719476736)*bb u t 9 3 2 4 +
    (32248341464149/34359738368)*bb u t 9 3 3 3 +
    (181844698003197/274877906944)*bb u t 9 3 4 2 +
    (68974794909131/274877906944)*bb u t 9 3 5 1 +
    (44076771423691/1099511627776)*bb u t 9 3 6 0 +
    (29874164997/2147483648)*bb u t 10 2 0 6 +
    (162041472429/2147483648)*bb u t 10 2 1 5 +
    (1469608021027/8589934592)*bb u t 10 2 2 4 +
    (893397011107/4294967296)*bb u t 10 2 3 3 +
    (4927970534843/34359738368)*bb u t 10 2 4 2 +
    (1832739914429/34359738368)*bb u t 10 2 5 1 +
    (1152760122813/137438953472)*bb u t 10 2 6 0 +
    (124337973/67108864)*bb u t 11 1 0 6 +
    (647921757/67108864)*bb u t 11 1 1 5 +
    (5622091379/268435456)*bb u t 11 1 2 4 +
    (3259539443/134217728)*bb u t 11 1 3 3 +
    (17126291851/1073741824)*bb u t 11 1 4 2 +
    (6079784557/1073741824)*bb u t 11 1 5 1 +
    (3675126637/4294967296)*bb u t 11 1 6 0 +
    (1632883/16777216)*bb u t 12 0 0 6 +
    (7746315/16777216)*bb u t 12 0 1 5 +
    (59605925/67108864)*bb u t 12 0 2 4 +
    (29607077/33554432)*bb u t 12 0 3 3 +
    (127571405/268435456)*bb u t 12 0 4 2 +
    (35318907/268435456)*bb u t 12 0 5 1 +
    (15981179/1073741824)*bb u t 12 0 6 0

theorem m3h_opp_rootRLRLRRRL_identity (u t : ℝ) :
    g_m3h_opp ((15/16)+(1/16)*u) ((1/8)+(1/16)*t)=m3h_opp_rootRLRLRRRL_bernstein u t := by
  unfold g_m3h_opp m3h_opp_rootRLRLRRRL_bernstein bb
  ring

theorem m3h_opp_rootRLRLRRRL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_opp ((15/16)+(1/16)*u) ((1/8)+(1/16)*t) := by
  rw [m3h_opp_rootRLRLRRRL_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m3h_opp_rootRLRLRRRL_bernstein bb
  positivity

def m3h_opp_rootRLRLRRRR_bernstein (u t : ℝ) : ℝ :=
    (196615252532620783909651/302231454903657293676544)*bb u t 0 12 0 6 +
    (145238257188263137311507/37778931862957161709568)*bb u t 0 12 1 5 +
    (179312371414187048821365/18889465931478580854784)*bb u t 0 12 2 4 +
    (14802023760244785336845/1180591620717411303424)*bb u t 0 12 3 3 +
    (11030527284729131274765/1180591620717411303424)*bb u t 0 12 4 2 +
    (549720850752878374947/147573952589676412928)*bb u t 0 12 5 1 +
    (45806699026455273931/73786976294838206464)*bb u t 0 12 6 0 +
    (34052985062393094700503/4722366482869645213696)*bb u t 1 11 0 6 +
    (25130280104946224809431/590295810358705651712)*bb u t 1 11 1 5 +
    (31006001057299190771985/295147905179352825856)*bb u t 1 11 2 4 +
    (2558741104102869395145/18446744073709551616)*bb u t 1 11 3 3 +
    (1906905971428929322185/18446744073709551616)*bb u t 1 11 4 2 +
    (95074893222369574311/2305843009213693952)*bb u t 1 11 5 1 +
    (7928810935507657263/1152921504606846976)*bb u t 1 11 6 0 +
    (21454985514162594495341/590295810358705651712)*bb u t 2 10 0 6 +
    (15815096054731539537901/73786976294838206464)*bb u t 2 10 1 5 +
    (19498018132151707081131/36893488147419103232)*bb u t 2 10 2 4 +
    (1608504551661041959379/2305843009213693952)*bb u t 2 10 3 3 +
    (1198855310929208526131/2305843009213693952)*bb u t 2 10 4 2 +
    (59805466767040859805/288230376151711744)*bb u t 2 10 5 1 +
    (4992502710294704469/144115188075855872)*bb u t 2 10 6 0 +
    (2028686556366937248185/18446744073709551616)*bb u t 3 9 0 6 +
    (1493338143408657398585/2305843009213693952)*bb u t 3 9 1 5 +
    (1839424244667304163775/1152921504606846976)*bb u t 3 9 2 4 +
    (151684212453027850695/72057594037927936)*bb u t 3 9 3 3 +
    (113069334217194225895/72057594037927936)*bb u t 3 9 4 2 +
    (5644415426891016105/9007199254740992)*bb u t 3 9 5 1 +
    (471777817899873985/4503599627370496)*bb u t 3 9 6 0 +
    (1023774750014272938261/4611686018427387904)*bb u t 4 8 0 6 +
    (752329561171401224725/576460752303423488)*bb u t 4 8 1 5 +
    (925652201213815647843/288230376151711744)*bb u t 4 8 2 4 +
    (76295562270398856075/18014398509481984)*bb u t 4 8 3 3 +
    (56883864151858789451/18014398509481984)*bb u t 4 8 4 2 +
    (2842162976033966085/2251799813685248)*bb u t 4 8 5 1 +
    (237932325025948125/1125899906842624)*bb u t 4 8 6 0 +
    (11312883110352873975/36028797018963968)*bb u t 5 7 0 6 +
    (8295460819313358583/4503599627370496)*bb u t 5 7 1 5 +
    (10192235107530788913/2251799813685248)*bb u t 5 7 2 4 +
    (839587346814996585/140737488355328)*bb u t 5 7 3 3 +
    (626148479286904361/140737488355328)*bb u t 5 7 4 2 +
    (31321680869519943/17592186044416)*bb u t 5 7 5 1 +
    (2627488156162959/8796093022208)*bb u t 5 7 6 0 +
    (1430790240493118043/4503599627370496)*bb u t 6 6 0 6 +
    (1046199264137959771/562949953421312)*bb u t 6 6 1 5 +
    (1283049762692495021/281474976710656)*bb u t 6 6 2 4 +
    (105612008526387461/17592186044416)*bb u t 6 6 3 3 +
    (78795378797123653/17592186044416)*bb u t 6 6 4 2 +
    (3947831812960875/2199023255552)*bb u t 6 6 5 1 +
    (332085941084947/1099511627776)*bb u t 6 6 6 0 +
    (32389714655379045/140737488355328)*bb u t 7 5 0 6 +
    (23591520173567845/17592186044416)*bb u t 7 5 1 5 +
    (28859249952218259/8796093022208)*bb u t 7 5 2 4 +
    (2373089003355195/549755813888)*bb u t 7 5 3 3 +
    (1771594294359803/549755813888)*bb u t 7 5 4 2 +
    (88961519082069/68719476736)*bb u t 7 5 5 1 +
    (7512273525165/34359738368)*bb u t 7 5 6 0 +
    (8245380250085277/70368744177664)*bb u t 8 4 0 6 +
    (5971450319810461/8796093022208)*bb u t 8 4 1 5 +
    (7277618329330011/4398046511104)*bb u t 8 4 2 4 +
    (597556230765891/274877906944)*bb u t 8 4 3 3 +
    (446522268508483/274877906944)*bb u t 8 4 4 2 +
    (22499018111885/34359738368)*bb u t 8 4 5 1 +
    (1910890781285/17179869184)*bb u t 8 4 6 0 +
    (44076771423691/1099511627776)*bb u t 9 3 0 6 +
    (31627759680971/137438953472)*bb u t 9 3 1 5 +
    (38312080066813/68719476736)*bb u t 9 3 2 4 +
    (3138279888981/4294967296)*bb u t 9 3 3 3 +
    (2348932964437/4294967296)*bb u t 9 3 4 2 +
    (119032025435/536870912)*bb u t 9 3 5 1 +
    (10205663555/268435456)*bb u t 9 3 6 0 +
    (1152760122813/137438953472)*bb u t 10 2 0 6 +
    (812770227005/17179869184)*bb u t 10 2 1 5 +
    (972993308187/8589934592)*bb u t 10 2 2 4 +
    (79334320707/536870912)*bb u t 10 2 3 3 +
    (59579415651/536870912)*bb u t 10 2 4 2 +
    (3053323373/67108864)*bb u t 10 2 5 1 +
    (266594149/33554432)*bb u t 10 2 6 0 +
    (3675126637/4294967296)*bb u t 11 1 0 6 +
    (2472797677/536870912)*bb u t 11 1 1 5 +
    (2863836459/268435456)*bb u t 11 1 2 4 +
    (230432851/16777216)*bb u t 11 1 3 3 +
    (174786099/16777216)*bb u t 11 1 4 2 +
    (9249181/2097152)*bb u t 11 1 5 1 +
    (848085/1048576)*bb u t 11 1 6 0 +
    (15981179/1073741824)*bb u t 12 0 0 6 +
    (6312315/134217728)*bb u t 12 0 1 5 +
    (3525005/67108864)*bb u t 12 0 2 4 +
    (159461/4194304)*bb u t 12 0 3 3 +
    (193061/4194304)*bb u t 12 0 4 2 +
    (22155/524288)*bb u t 12 0 5 1 +
    (3635/262144)*bb u t 12 0 6 0

theorem m3h_opp_rootRLRLRRRR_identity (u t : ℝ) :
    g_m3h_opp ((15/16)+(1/16)*u) ((3/16)+(1/16)*t)=m3h_opp_rootRLRLRRRR_bernstein u t := by
  unfold g_m3h_opp m3h_opp_rootRLRLRRRR_bernstein bb
  ring

theorem m3h_opp_rootRLRLRRRR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_opp ((15/16)+(1/16)*u) ((3/16)+(1/16)*t) := by
  rw [m3h_opp_rootRLRLRRRR_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m3h_opp_rootRLRLRRRR_bernstein bb
  positivity

theorem m3h_opp_rootRLRLRRR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_opp ((15/16)+(1/16)*u) ((1/8)+(1/8)*t) := by
  by_cases h : t ≤ 1/2
  · have hp := m3h_opp_rootRLRLRRRL_nonneg u (2*t) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring
  · have hp := m3h_opp_rootRLRLRRRR_nonneg u (2*t-1) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring

theorem m3h_opp_rootRLRLRR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_opp ((7/8)+(1/8)*u) ((1/8)+(1/8)*t) := by
  by_cases h : u ≤ 1/2
  · have hp := m3h_opp_rootRLRLRRL_nonneg (2*u) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring
  · have hp := m3h_opp_rootRLRLRRR_nonneg (2*u-1) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring

theorem m3h_opp_rootRLRLR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_opp ((7/8)+(1/8)*u) (0+(1/4)*t) := by
  by_cases h : t ≤ 1/2
  · have hp := m3h_opp_rootRLRLRL_nonneg u (2*t) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring
  · have hp := m3h_opp_rootRLRLRR_nonneg u (2*t-1) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring

theorem m3h_opp_rootRLRL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_opp ((3/4)+(1/4)*u) (0+(1/4)*t) := by
  by_cases h : u ≤ 1/2
  · have hp := m3h_opp_rootRLRLL_nonneg (2*u) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring
  · have hp := m3h_opp_rootRLRLR_nonneg (2*u-1) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring

def m3h_opp_rootRLRR_bernstein (u t : ℝ) : ℝ :=
    (9050170387099/4398046511104)*bb u t 0 12 0 6 +
    (13342009181649/1099511627776)*bb u t 0 12 1 5 +
    (32912222287893/1099511627776)*bb u t 0 12 2 4 +
    (5434951643143/137438953472)*bb u t 0 12 3 3 +
    (8112576029973/274877906944)*bb u t 0 12 4 2 +
    (810971371473/68719476736)*bb u t 0 12 5 1 +
    (135752561563/68719476736)*bb u t 0 12 6 0 +
    (6356063658531/274877906944)*bb u t 1 11 0 6 +
    (9364420959273/68719476736)*bb u t 1 11 1 5 +
    (23110735134381/68719476736)*bb u t 1 11 2 4 +
    (3822501723279/8589934592)*bb u t 1 11 3 3 +
    (5721793257933/17179869184)*bb u t 1 11 4 2 +
    (574308470121/4294967296)*bb u t 1 11 5 1 +
    (96649757379/4294967296)*bb u t 1 11 6 0 +
    (16233812846589/137438953472)*bb u t 2 10 0 6 +
    (23905511258151/34359738368)*bb u t 2 10 1 5 +
    (59049573374363/34359738368)*bb u t 2 10 2 4 +
    (9789798633673/4294967296)*bb u t 2 10 3 3 +
    (14711130289923/8589934592)*bb u t 2 10 4 2 +
    (1484644803767/2147483648)*bb u t 2 10 5 1 +
    (251593770053/2147483648)*bb u t 2 10 6 0 +
    (6220012374565/17179869184)*bb u t 3 9 0 6 +
    (9156689159295/4294967296)*bb u t 3 9 1 5 +
    (22652008686019/4294967296)*bb u t 3 9 2 4 +
    (3768199574529/536870912)*bb u t 3 9 3 3 +
    (5692699909179/1073741824)*bb u t 3 9 4 2 +
    (578681147311/268435456)*bb u t 3 9 5 1 +
    (98955391037/268435456)*bb u t 3 9 6 0 +
    (12712437504765/17179869184)*bb u t 4 8 0 6 +
    (18714277271895/4294967296)*bb u t 4 8 1 5 +
    (46405031991395/4294967296)*bb u t 4 8 2 4 +
    (7756817673761/536870912)*bb u t 4 8 3 3 +
    (11803959064179/1073741824)*bb u t 4 8 4 2 +
    (1211501044919/268435456)*bb u t 4 8 5 1 +
    (209601219277/268435456)*bb u t 4 8 6 0 +
    (568480910643/536870912)*bb u t 5 7 0 6 +
    (837241180665/134217728)*bb u t 5 7 1 5 +
    (2083586444429/134217728)*bb u t 5 7 2 4 +
    (350675314223/16777216)*bb u t 5 7 3 3 +
    (538990976925/33554432)*bb u t 5 7 4 2 +
    (56030880089/8388608)*bb u t 5 7 5 1 +
    (9840788995/8388608)*bb u t 5 7 6 0 +
    (290637502267/268435456)*bb u t 6 6 0 6 +
    (428528278353/67108864)*bb u t 6 6 1 5 +
    (1072340408293/67108864)*bb u t 6 6 2 4 +
    (182263701431/8388608)*bb u t 6 6 3 3 +
    (284034132725/16777216)*bb u t 6 6 4 2 +
    (30034901393/4194304)*bb u t 6 6 5 1 +
    (5378100875/4194304)*bb u t 6 6 6 0 +
    (26549414865/33554432)*bb u t 7 5 0 6 +
    (39234897363/8388608)*bb u t 7 5 1 5 +
    (99020683727/8388608)*bb u t 7 5 2 4 +
    (17074987781/1048576)*bb u t 7 5 3 3 +
    (27130455423/2097152)*bb u t 7 5 4 2 +
    (2935510355/524288)*bb u t 7 5 5 1 +
    (538859329/524288)*bb u t 7 5 6 0 +
    (27191118965/67108864)*bb u t 8 4 0 6 +
    (40356341855/16777216)*bb u t 8 4 1 5 +
    (103252244571/16777216)*bb u t 8 4 2 4 +
    (18199108617/2097152)*bb u t 8 4 3 3 +
    (29736468955/4194304)*bb u t 8 4 4 2 +
    (3319668703/1048576)*bb u t 8 4 5 1 +
    (629121525/1048576)*bb u t 8 4 6 0 +
    (581377415/4194304)*bb u t 9 3 0 6 +
    (870067925/1048576)*bb u t 9 3 1 5 +
    (2278918473/1048576)*bb u t 9 3 2 4 +
    (416077443/131072)*bb u t 9 3 3 3 +
    (708893993/262144)*bb u t 9 3 4 2 +
    (82642197/65536)*bb u t 9 3 5 1 +
    (16315879/65536)*bb u t 9 3 6 0 +
    (59973229/2097152)*bb u t 10 2 0 6 +
    (91389143/524288)*bb u t 10 2 1 5 +
    (250566203/524288)*bb u t 10 2 2 4 +
    (48687465/65536)*bb u t 10 2 3 3 +
    (88641331/131072)*bb u t 10 2 4 2 +
    (10989639/32768)*bb u t 10 2 5 1 +
    (2286597/32768)*bb u t 10 2 6 0 +
    (717225/262144)*bb u t 11 1 0 6 +
    (1153387/65536)*bb u t 11 1 1 5 +
    (3553807/65536)*bb u t 11 1 2 4 +
    (787845/8192)*bb u t 11 1 3 3 +
    (1610519/16384)*bb u t 11 1 4 2 +
    (218619/4096)*bb u t 11 1 5 1 +
    (48657/4096)*bb u t 11 1 6 0 +
    (3635/262144)*bb u t 12 0 0 6 +
    (16185/65536)*bb u t 12 0 1 5 +
    (112109/65536)*bb u t 12 0 2 4 +
    (38543/8192)*bb u t 12 0 3 3 +
    (100445/16384)*bb u t 12 0 4 2 +
    (15705/4096)*bb u t 12 0 5 1 +
    (3811/4096)*bb u t 12 0 6 0

theorem m3h_opp_rootRLRR_identity (u t : ℝ) :
    g_m3h_opp ((3/4)+(1/4)*u) ((1/4)+(1/4)*t)=m3h_opp_rootRLRR_bernstein u t := by
  unfold g_m3h_opp m3h_opp_rootRLRR_bernstein bb
  ring

theorem m3h_opp_rootRLRR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_opp ((3/4)+(1/4)*u) ((1/4)+(1/4)*t) := by
  rw [m3h_opp_rootRLRR_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m3h_opp_rootRLRR_bernstein bb
  positivity

theorem m3h_opp_rootRLR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_opp ((3/4)+(1/4)*u) (0+(1/2)*t) := by
  by_cases h : t ≤ 1/2
  · have hp := m3h_opp_rootRLRL_nonneg u (2*t) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring
  · have hp := m3h_opp_rootRLRR_nonneg u (2*t-1) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring

theorem m3h_opp_rootRL_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_opp ((1/2)+(1/2)*u) (0+(1/2)*t) := by
  by_cases h : u ≤ 1/2
  · have hp := m3h_opp_rootRLL_nonneg (2*u) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring
  · have hp := m3h_opp_rootRLR_nonneg (2*u-1) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring

def m3h_opp_rootRR_bernstein (u t : ℝ) : ℝ :=
    (51699163/16777216)*bb u t 0 12 0 6 +
    (76123377/4194304)*bb u t 0 12 1 5 +
    (186604517/4194304)*bb u t 0 12 2 4 +
    (30450167/524288)*bb u t 0 12 3 3 +
    (44633717/1048576)*bb u t 0 12 4 2 +
    (4350801/262144)*bb u t 0 12 5 1 +
    (704555/262144)*bb u t 0 12 6 0 +
    (73629645/2097152)*bb u t 1 11 0 6 +
    (108189999/524288)*bb u t 1 11 1 5 +
    (264752111/524288)*bb u t 1 11 2 4 +
    (43140549/65536)*bb u t 1 11 3 3 +
    (63161323/131072)*bb u t 1 11 4 2 +
    (6150823/32768)*bb u t 1 11 5 1 +
    (995097/32768)*bb u t 1 11 6 0 +
    (381536229/2097152)*bb u t 2 10 0 6 +
    (559826091/524288)*bb u t 2 10 1 5 +
    (1369081029/524288)*bb u t 2 10 2 4 +
    (223124103/65536)*bb u t 2 10 3 3 +
    (326997975/131072)*bb u t 2 10 4 2 +
    (31902351/32768)*bb u t 2 10 5 1 +
    (5174287/32768)*bb u t 2 10 6 0 +
    (296991827/524288)*bb u t 3 9 0 6 +
    (435714381/131072)*bb u t 3 9 1 5 +
    (1067030651/131072)*bb u t 3 9 2 4 +
    (174421961/16384)*bb u t 3 9 3 3 +
    (256849561/32768)*bb u t 3 9 4 2 +
    (25226065/8192)*bb u t 3 9 5 1 +
    (4125945/8192)*bb u t 3 9 6 0 +
    (1236594765/1048576)*bb u t 4 8 0 6 +
    (1818107071/262144)*bb u t 4 8 1 5 +
    (4473933895/262144)*bb u t 4 8 2 4 +
    (737003301/32768)*bb u t 4 8 3 3 +
    (1097165679/65536)*bb u t 4 8 4 2 +
    (109291595/16384)*bb u t 4 8 5 1 +
    (18183845/16384)*bb u t 4 8 6 0 +
    (113240557/65536)*bb u t 5 7 0 6 +
    (167499471/16384)*bb u t 5 7 1 5 +
    (416490799/16384)*bb u t 5 7 2 4 +
    (69649877/2048)*bb u t 5 7 3 3 +
    (105764291/4096)*bb u t 5 7 4 2 +
    (10795871/1024)*bb u t 5 7 5 1 +
    (1847249/1024)*bb u t 5 7 6 0 +
    (119651371/65536)*bb u t 6 6 0 6 +
    (179185321/16384)*bb u t 6 6 1 5 +
    (454108641/16384)*bb u t 6 6 2 4 +
    (77907039/2048)*bb u t 6 6 3 3 +
    (122096723/4096)*bb u t 6 6 4 2 +
    (12923855/1024)*bb u t 6 6 5 1 +
    (2298765/1024)*bb u t 6 6 6 0 +
    (22957519/16384)*bb u t 7 5 0 6 +
    (35159589/4096)*bb u t 7 5 1 5 +
    (91959061/4096)*bb u t 7 5 2 4 +
    (16406171/512)*bb u t 7 5 3 3 +
    (26882231/1024)*bb u t 7 5 4 2 +
    (2982035/256)*bb u t 7 5 5 1 +
    (555137/256)*bb u t 7 5 6 0 +
    (50827317/65536)*bb u t 8 4 0 6 +
    (80835007/16384)*bb u t 8 4 1 5 +
    (221844331/16384)*bb u t 8 4 2 4 +
    (41776257/2048)*bb u t 8 4 3 3 +
    (72347115/4096)*bb u t 8 4 4 2 +
    (8456495/1024)*bb u t 8 4 5 1 +
    (1647605/1024)*bb u t 8 4 6 0 +
    (2477609/8192)*bb u t 9 3 0 6 +
    (4183347/2048)*bb u t 9 3 1 5 +
    (12280667/2048)*bb u t 9 3 2 4 +
    (2471777/256)*bb u t 9 3 3 3 +
    (4545847/512)*bb u t 9 3 4 2 +
    (558835/128)*bb u t 9 3 5 1 +
    (113205/128)*bb u t 9 3 6 0 +
    (648741/8192)*bb u t 10 2 0 6 +
    (1197603/2048)*bb u t 10 2 1 5 +
    (3828345/2048)*bb u t 10 2 2 4 +
    (828243/256)*bb u t 10 2 3 3 +
    (1612467/512)*bb u t 10 2 4 2 +
    (206787/128)*bb u t 10 2 5 1 +
    (43111/128)*bb u t 10 2 6 0 +
    (25791/2048)*bb u t 11 1 0 6 +
    (53865/512)*bb u t 11 1 1 5 +
    (189491/512)*bb u t 11 1 2 4 +
    (43905/64)*bb u t 11 1 3 3 +
    (89617/128)*bb u t 11 1 4 2 +
    (11857/32)*bb u t 11 1 5 1 +
    (2517/32)*bb u t 11 1 6 0 +
    (3811/4096)*bb u t 12 0 0 6 +
    (9297/1024)*bb u t 12 0 1 5 +
    (35945/1024)*bb u t 12 0 2 4 +
    (8819/128)*bb u t 12 0 3 3 +
    (18641/256)*bb u t 12 0 4 2 +
    (2517/64)*bb u t 12 0 5 1 +
    (539/64)*bb u t 12 0 6 0

theorem m3h_opp_rootRR_identity (u t : ℝ) :
    g_m3h_opp ((1/2)+(1/2)*u) ((1/2)+(1/2)*t)=m3h_opp_rootRR_bernstein u t := by
  unfold g_m3h_opp m3h_opp_rootRR_bernstein bb
  ring

theorem m3h_opp_rootRR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_opp ((1/2)+(1/2)*u) ((1/2)+(1/2)*t) := by
  rw [m3h_opp_rootRR_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold m3h_opp_rootRR_bernstein bb
  positivity

theorem m3h_opp_rootR_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_opp ((1/2)+(1/2)*u) (0+1*t) := by
  by_cases h : t ≤ 1/2
  · have hp := m3h_opp_rootRL_nonneg u (2*t) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring
  · have hp := m3h_opp_rootRR_nonneg u (2*t-1) hu hu1 (by linarith) (by linarith)
    convert hp using 1
    congr 1
    ring

theorem m3h_opp_root_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_opp (0+1*u) (0+1*t) := by
  by_cases h : u ≤ 1/2
  · have hp := m3h_opp_rootL_nonneg (2*u) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring
  · have hp := m3h_opp_rootR_nonneg (2*u-1) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring

theorem m3h_opp_unit_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_m3h_opp u t := by simpa using m3h_opp_root_nonneg u t hu hu1 ht ht1

theorem m3h_opp_triangle_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ popp (3/2) 11 u (u*t) := by
  rw [m3h_opp_triangle_identity]
  exact m3h_opp_unit_nonneg u t hu hu1 ht ht1

theorem m3h_opp_square_nonneg (u v : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ popp (3/2) 11 u v :=
  square_from_triangle (popp (3/2) 11) (popp_symmetry (3/2) 11)
    m3h_opp_triangle_nonneg u v hu hu1 hv hv1

end
end KuramotoRound4CubicPair

#print axioms KuramotoRound4CubicPair.cubic_upper_square
#print axioms KuramotoRound4CubicPair.cubic_radical_enclosure
#print axioms KuramotoRound4CubicPair.adjacent_sign_difference
#print axioms KuramotoRound4CubicPair.same_coefficient_identity
#print axioms KuramotoRound4CubicPair.opposite_numerator_identity
#print axioms KuramotoRound4CubicPair.padj_symmetry
#print axioms KuramotoRound4CubicPair.popp_symmetry
#print axioms KuramotoRound4CubicPair.m1_adj_triangle_identity
#print axioms KuramotoRound4CubicPair.m1_adj_rootL_identity
#print axioms KuramotoRound4CubicPair.m1_adj_rootL_nonneg
#print axioms KuramotoRound4CubicPair.m1_adj_rootRL_identity
#print axioms KuramotoRound4CubicPair.m1_adj_rootRL_nonneg
#print axioms KuramotoRound4CubicPair.m1_adj_rootRR_identity
#print axioms KuramotoRound4CubicPair.m1_adj_rootRR_nonneg
#print axioms KuramotoRound4CubicPair.m1_adj_rootR_nonneg
#print axioms KuramotoRound4CubicPair.m1_adj_root_nonneg
#print axioms KuramotoRound4CubicPair.m1_adj_unit_nonneg
#print axioms KuramotoRound4CubicPair.m1_adj_triangle_nonneg
#print axioms KuramotoRound4CubicPair.m1_adj_square_nonneg
#print axioms KuramotoRound4CubicPair.m1_opp_triangle_identity
#print axioms KuramotoRound4CubicPair.m1_opp_rootL_identity
#print axioms KuramotoRound4CubicPair.m1_opp_rootL_nonneg
#print axioms KuramotoRound4CubicPair.m1_opp_rootRL_identity
#print axioms KuramotoRound4CubicPair.m1_opp_rootRL_nonneg
#print axioms KuramotoRound4CubicPair.m1_opp_rootRR_identity
#print axioms KuramotoRound4CubicPair.m1_opp_rootRR_nonneg
#print axioms KuramotoRound4CubicPair.m1_opp_rootR_nonneg
#print axioms KuramotoRound4CubicPair.m1_opp_root_nonneg
#print axioms KuramotoRound4CubicPair.m1_opp_unit_nonneg
#print axioms KuramotoRound4CubicPair.m1_opp_triangle_nonneg
#print axioms KuramotoRound4CubicPair.m1_opp_square_nonneg
#print axioms KuramotoRound4CubicPair.mh_adj_triangle_identity
#print axioms KuramotoRound4CubicPair.mh_adj_rootL_identity
#print axioms KuramotoRound4CubicPair.mh_adj_rootL_nonneg
#print axioms KuramotoRound4CubicPair.mh_adj_rootR_identity
#print axioms KuramotoRound4CubicPair.mh_adj_rootR_nonneg
#print axioms KuramotoRound4CubicPair.mh_adj_root_nonneg
#print axioms KuramotoRound4CubicPair.mh_adj_unit_nonneg
#print axioms KuramotoRound4CubicPair.mh_adj_triangle_nonneg
#print axioms KuramotoRound4CubicPair.mh_adj_square_nonneg
#print axioms KuramotoRound4CubicPair.mh_opp_triangle_identity
#print axioms KuramotoRound4CubicPair.mh_opp_rootL_identity
#print axioms KuramotoRound4CubicPair.mh_opp_rootL_nonneg
#print axioms KuramotoRound4CubicPair.mh_opp_rootRL_identity
#print axioms KuramotoRound4CubicPair.mh_opp_rootRL_nonneg
#print axioms KuramotoRound4CubicPair.mh_opp_rootRR_identity
#print axioms KuramotoRound4CubicPair.mh_opp_rootRR_nonneg
#print axioms KuramotoRound4CubicPair.mh_opp_rootR_nonneg
#print axioms KuramotoRound4CubicPair.mh_opp_root_nonneg
#print axioms KuramotoRound4CubicPair.mh_opp_unit_nonneg
#print axioms KuramotoRound4CubicPair.mh_opp_triangle_nonneg
#print axioms KuramotoRound4CubicPair.mh_opp_square_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_triangle_identity
#print axioms KuramotoRound4CubicPair.m3h_adj_rootLL_identity
#print axioms KuramotoRound4CubicPair.m3h_adj_rootLL_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_rootLRL_identity
#print axioms KuramotoRound4CubicPair.m3h_adj_rootLRL_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_rootLRR_identity
#print axioms KuramotoRound4CubicPair.m3h_adj_rootLRR_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_rootLR_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_rootL_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_rootRLL_identity
#print axioms KuramotoRound4CubicPair.m3h_adj_rootRLL_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_rootRLRLL_identity
#print axioms KuramotoRound4CubicPair.m3h_adj_rootRLRLL_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_rootRLRLRL_identity
#print axioms KuramotoRound4CubicPair.m3h_adj_rootRLRLRL_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_rootRLRLRR_identity
#print axioms KuramotoRound4CubicPair.m3h_adj_rootRLRLRR_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_rootRLRLR_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_rootRLRL_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_rootRLRR_identity
#print axioms KuramotoRound4CubicPair.m3h_adj_rootRLRR_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_rootRLR_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_rootRL_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_rootRR_identity
#print axioms KuramotoRound4CubicPair.m3h_adj_rootRR_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_rootR_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_root_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_unit_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_triangle_nonneg
#print axioms KuramotoRound4CubicPair.m3h_adj_square_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_triangle_identity
#print axioms KuramotoRound4CubicPair.m3h_opp_rootL_identity
#print axioms KuramotoRound4CubicPair.m3h_opp_rootL_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLL_identity
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLL_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLRLL_identity
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLRLL_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLRLRL_identity
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLRLRL_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLRLRRL_identity
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLRLRRL_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLRLRRRL_identity
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLRLRRRL_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLRLRRRR_identity
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLRLRRRR_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLRLRRR_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLRLRR_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLRLR_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLRL_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLRR_identity
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLRR_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRLR_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRL_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRR_identity
#print axioms KuramotoRound4CubicPair.m3h_opp_rootRR_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_rootR_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_root_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_unit_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_triangle_nonneg
#print axioms KuramotoRound4CubicPair.m3h_opp_square_nonneg
