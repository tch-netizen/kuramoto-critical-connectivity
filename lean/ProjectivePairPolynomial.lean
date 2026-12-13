/- Round12 replay of the existing exact Bernstein polynomial identities.
Source: kuramoto-cert/KuramotoCert/Round4PairConstants.lean. The physical
projective bridge is supplied separately; this module alone asserts no threshold. -/
import Mathlib

/-!
A1e finite polynomial certificate, generated as explicit rational identities.
Lean checks every coefficient through ring normalization and positivity.
This module does not assert the global synchronization threshold theorem.
-/
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace KuramotoRound4Pair
noncomputable section

def lo (z : ℝ) : ℝ := 1+z/2-z^2/8
def hi (z : ℝ) : ℝ := 1+z/2

theorem lower_square_identity (z : ℝ) :
    1+z-(lo z)^2=z^3*(8-z)/64 := by unfold lo; ring

theorem upper_square_identity (z : ℝ) :
    (hi z)^2-(1+z)=z^2/4 := by unfold hi; ring

def padj (u v : ℝ) : ℝ :=
  3*u^2*v^2*lo (u^2)*lo (v^2)+5*u^2*lo (v^2)+5*v^2*lo (u^2)
  -(2+u+v)*(u+v)^2

def popp (u v : ℝ) : ℝ :=
  4*u^2*v^2*lo (u^2)*lo (v^2)+4+2*(u^2+v^2)+(1-u*v)*(u-v)^2
  -5*u^2*hi (v^2)-5*v^2*hi (u^2)

def bb (u t : ℝ) (i n j m : ℕ) : ℝ :=
  u^i*(1-u)^n*t^j*(1-t)^m

theorem bernstein_basis_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (i n j m : ℕ) : 0 ≤ bb u t i n j m := by
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold bb
  positivity

def g_adjacent (u t : ℝ) : ℝ :=
  ((3/64)) * u^10 * t^6 + ((-3/16)) * u^8 * t^6 + ((-3/16)) * u^8 * t^4 + ((-3/8)) * u^6 * t^6 + ((3/4)) * u^6 * t^4 + ((-3/8)) * u^6 * t^2 + ((7/8)) * u^4 * t^4 + ((7/8)) * u^4 * t^2 + (8) * u^2 * t^2 + (-1) * u^1 * t^3 + (-3) * u^1 * t^2 + (-3) * u^1 * t^1 + (-1) * u^1 * t^0 + (3) * u^0 * t^2 + (-4) * u^0 * t^1 + (3) * u^0 * t^0

def g_opposite (u t : ℝ) : ℝ :=
  ((1/16)) * u^12 * t^6 + ((-1/4)) * u^10 * t^6 + ((-1/4)) * u^10 * t^4 + ((-1/2)) * u^8 * t^6 + (1) * u^8 * t^4 + ((-1/2)) * u^8 * t^2 + (2) * u^6 * t^4 + (2) * u^6 * t^2 + (-1) * u^4 * t^3 + (1) * u^4 * t^2 + (-1) * u^4 * t^1 + (-2) * u^2 * t^2 + (-2) * u^2 * t^1 + (-2) * u^2 * t^0 + (4) * u^0 * t^0

theorem adjacent_triangle_identity (u t : ℝ) :
    padj u (u*t)=u^2*g_adjacent u t := by
  unfold padj lo g_adjacent
  ring

theorem opposite_triangle_identity (u t : ℝ) :
    popp u (u*t)=g_opposite u t := by
  unfold popp lo hi g_opposite
  ring

def adj_left_bernstein (u t : ℝ) : ℝ :=
    3 * bb u t 0 10 0 6 +
    14 * bb u t 0 10 1 5 +
    28 * bb u t 0 10 2 4 +
    32 * bb u t 0 10 3 3 +
    23 * bb u t 0 10 4 2 +
    10 * bb u t 0 10 5 1 +
    2 * bb u t 0 10 6 0 +
    (59/2) * bb u t 1 9 0 6 +
    (271/2) * bb u t 1 9 1 5 +
    (527/2) * bb u t 1 9 2 4 +
    (577/2) * bb u t 1 9 3 3 +
    197 * bb u t 1 9 4 2 +
    82 * bb u t 1 9 5 1 +
    16 * bb u t 1 9 6 0 +
    (261/2) * bb u t 2 8 0 6 +
    (1179/2) * bb u t 2 8 1 5 +
    (2227/2) * bb u t 2 8 2 4 +
    (2329/2) * bb u t 2 8 3 3 +
    750 * bb u t 2 8 4 2 +
    296 * bb u t 2 8 5 1 +
    56 * bb u t 2 8 6 0 +
    342 * bb u t 3 7 0 6 +
    1518 * bb u t 3 7 1 5 +
    2782 * bb u t 3 7 2 4 +
    2770 * bb u t 3 7 3 3 +
    1668 * bb u t 3 7 4 2 +
    616 * bb u t 3 7 5 1 +
    112 * bb u t 3 7 6 0 +
    588 * bb u t 4 6 0 6 +
    2562 * bb u t 4 6 1 5 +
    (582407/128) * bb u t 4 6 2 4 +
    (137543/32) * bb u t 4 6 3 3 +
    (306481/128) * bb u t 4 6 4 2 +
    (51989/64) * bb u t 4 6 5 1 +
    (8967/64) * bb u t 4 6 6 0 +
    693 * bb u t 5 5 0 6 +
    2961 * bb u t 5 5 1 5 +
    (325717/64) * bb u t 5 5 2 4 +
    (72709/16) * bb u t 5 5 3 3 +
    (147987/64) * bb u t 5 5 4 2 +
    (22463/32) * bb u t 5 5 5 1 +
    (3605/32) * bb u t 5 5 6 0 +
    567 * bb u t 6 4 0 6 +
    2373 * bb u t 6 4 1 5 +
    (2018209/512) * bb u t 6 4 2 4 +
    (424225/128) * bb u t 6 4 3 3 +
    (48567/32) * bb u t 6 4 4 2 +
    (25403/64) * bb u t 6 4 5 1 +
    (3689/64) * bb u t 6 4 6 0 +
    318 * bb u t 7 3 0 6 +
    1302 * bb u t 7 3 1 5 +
    (267145/128) * bb u t 7 3 2 4 +
    (52681/32) * bb u t 7 3 3 3 +
    (10681/16) * bb u t 7 3 4 2 +
    (2281/16) * bb u t 7 3 5 1 +
    (291/16) * bb u t 7 3 6 0 +
    117 * bb u t 8 2 0 6 +
    468 * bb u t 8 2 1 5 +
    (185033/256) * bb u t 8 2 2 4 +
    (34121/64) * bb u t 8 2 3 3 +
    (772509/4096) * bb u t 8 2 4 2 +
    (63325/2048) * bb u t 8 2 5 1 +
    (7453/2048) * bb u t 8 2 6 0 +
    (51/2) * bb u t 9 1 0 6 +
    (199/2) * bb u t 9 1 1 5 +
    (18919/128) * bb u t 9 1 2 4 +
    (3255/32) * bb u t 9 1 3 3 +
    (63901/2048) * bb u t 9 1 4 2 +
    (4061/1024) * bb u t 9 1 5 1 +
    (669/1024) * bb u t 9 1 6 0 +
    (5/2) * bb u t 10 0 0 6 +
    (19/2) * bb u t 10 0 1 5 +
    (6937/512) * bb u t 10 0 2 4 +
    (1113/128) * bb u t 10 0 3 3 +
    (9661/4096) * bb u t 10 0 4 2 +
    (669/2048) * bb u t 10 0 5 1 +
    (7075/65536) * bb u t 10 0 6 0

theorem adj_left_identity (u t : ℝ) :
    g_adjacent (u/2) t = adj_left_bernstein u t := by
  unfold g_adjacent adj_left_bernstein bb
  ring

theorem adj_left_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_adjacent (u/2) t := by
  rw [adj_left_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold adj_left_bernstein bb
  positivity

def adj_right_bernstein (u t : ℝ) : ℝ :=
    (5/2) * bb u t 0 10 0 6 +
    (19/2) * bb u t 0 10 1 5 +
    (6937/512) * bb u t 0 10 2 4 +
    (1113/128) * bb u t 0 10 3 3 +
    (9661/4096) * bb u t 0 10 4 2 +
    (669/2048) * bb u t 0 10 5 1 +
    (7075/65536) * bb u t 0 10 6 0 +
    (49/2) * bb u t 1 9 0 6 +
    (181/2) * bb u t 1 9 1 5 +
    (7883/64) * bb u t 1 9 2 4 +
    (1155/16) * bb u t 1 9 3 3 +
    (32709/2048) * bb u t 1 9 4 2 +
    (2629/1024) * bb u t 1 9 5 1 +
    (24671/16384) * bb u t 1 9 6 0 +
    108 * bb u t 2 8 0 6 +
    387 * bb u t 2 8 1 5 +
    (128279/256) * bb u t 2 8 2 4 +
    (17111/64) * bb u t 2 8 3 3 +
    (211053/4096) * bb u t 2 8 4 2 +
    (37549/2048) * bb u t 2 8 5 1 +
    (185327/16384) * bb u t 2 8 6 0 +
    282 * bb u t 3 7 0 6 +
    978 * bb u t 3 7 1 5 +
    (153663/128) * bb u t 3 7 2 4 +
    (18687/32) * bb u t 3 7 3 3 +
    (31055/256) * bb u t 3 7 4 2 +
    (12119/128) * bb u t 3 7 5 1 +
    (50789/1024) * bb u t 3 7 6 0 +
    483 * bb u t 4 6 0 6 +
    1617 * bb u t 4 6 1 5 +
    (959529/512) * bb u t 4 6 2 4 +
    (107433/128) * bb u t 4 6 3 3 +
    (64681/256) * bb u t 4 6 4 2 +
    (37975/128) * bb u t 4 6 5 1 +
    (275051/2048) * bb u t 4 6 6 0 +
    567 * bb u t 5 5 0 6 +
    1827 * bb u t 5 5 1 5 +
    (254693/128) * bb u t 5 5 2 4 +
    (26885/32) * bb u t 5 5 3 3 +
    (27891/64) * bb u t 5 5 4 2 +
    (18473/32) * bb u t 5 5 5 1 +
    (120365/512) * bb u t 5 5 6 0 +
    462 * bb u t 6 4 0 6 +
    1428 * bb u t 6 4 1 5 +
    (92997/64) * bb u t 6 4 2 4 +
    (9669/16) * bb u t 6 4 3 3 +
    (17441/32) * bb u t 6 4 4 2 +
    (11543/16) * bb u t 6 4 5 1 +
    (139307/512) * bb u t 6 4 6 0 +
    258 * bb u t 7 3 0 6 +
    762 * bb u t 7 3 1 5 +
    (2877/4) * bb u t 7 3 2 4 +
    315 * bb u t 7 3 3 3 +
    (913/2) * bb u t 7 3 4 2 +
    583 * bb u t 7 3 5 1 +
    (13277/64) * bb u t 7 3 6 0 +
    (189/2) * bb u t 8 2 0 6 +
    (531/2) * bb u t 8 2 1 5 +
    (7369/32) * bb u t 8 2 2 4 +
    (925/8) * bb u t 8 2 3 3 +
    (3855/16) * bb u t 8 2 4 2 +
    (2365/8) * bb u t 8 2 5 1 +
    (25703/256) * bb u t 8 2 6 0 +
    (41/2) * bb u t 9 1 0 6 +
    (109/2) * bb u t 9 1 1 5 +
    (343/8) * bb u t 9 1 2 4 +
    27 * bb u t 9 1 3 3 +
    (579/8) * bb u t 9 1 4 2 +
    (343/4) * bb u t 9 1 5 1 +
    (1791/64) * bb u t 9 1 6 0 +
    2 * bb u t 10 0 0 6 +
    5 * bb u t 10 0 1 5 +
    (7/2) * bb u t 10 0 2 4 +
    3 * bb u t 10 0 3 3 +
    (151/16) * bb u t 10 0 4 2 +
    (87/8) * bb u t 10 0 5 1 +
    (219/64) * bb u t 10 0 6 0

theorem adj_right_identity (u t : ℝ) :
    g_adjacent ((1+u)/2) t = adj_right_bernstein u t := by
  unfold g_adjacent adj_right_bernstein bb
  ring

theorem adj_right_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_adjacent ((1+u)/2) t := by
  rw [adj_right_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold adj_right_bernstein bb
  positivity

def opp_full_bernstein (u t : ℝ) : ℝ :=
    4 * bb u t 0 12 0 6 +
    24 * bb u t 0 12 1 5 +
    60 * bb u t 0 12 2 4 +
    80 * bb u t 0 12 3 3 +
    60 * bb u t 0 12 4 2 +
    24 * bb u t 0 12 5 1 +
    4 * bb u t 0 12 6 0 +
    48 * bb u t 1 11 0 6 +
    288 * bb u t 1 11 1 5 +
    720 * bb u t 1 11 2 4 +
    960 * bb u t 1 11 3 3 +
    720 * bb u t 1 11 4 2 +
    288 * bb u t 1 11 5 1 +
    48 * bb u t 1 11 6 0 +
    262 * bb u t 2 10 0 6 +
    1570 * bb u t 2 10 1 5 +
    3918 * bb u t 2 10 2 4 +
    5212 * bb u t 2 10 3 3 +
    3898 * bb u t 2 10 4 2 +
    1554 * bb u t 2 10 5 1 +
    258 * bb u t 2 10 6 0 +
    860 * bb u t 3 9 0 6 +
    5140 * bb u t 3 9 1 5 +
    12780 * bb u t 3 9 2 4 +
    16920 * bb u t 3 9 3 3 +
    12580 * bb u t 3 9 4 2 +
    4980 * bb u t 3 9 5 1 +
    820 * bb u t 3 9 6 0 +
    1890 * bb u t 4 8 0 6 +
    11249 * bb u t 4 8 1 5 +
    27806 * bb u t 4 8 2 4 +
    36533 * bb u t 4 8 3 3 +
    26903 * bb u t 4 8 4 2 +
    10526 * bb u t 4 8 5 1 +
    1709 * bb u t 4 8 6 0 +
    2928 * bb u t 5 7 0 6 +
    17320 * bb u t 5 7 1 5 +
    42448 * bb u t 5 7 2 4 +
    55144 * bb u t 5 7 3 3 +
    40024 * bb u t 5 7 4 2 +
    15376 * bb u t 5 7 5 1 +
    2440 * bb u t 5 7 6 0 +
    3276 * bb u t 6 6 0 6 +
    19208 * bb u t 6 6 1 5 +
    46510 * bb u t 6 6 2 4 +
    59452 * bb u t 6 6 3 3 +
    42238 * bb u t 6 6 4 2 +
    15776 * bb u t 6 6 5 1 +
    2412 * bb u t 6 6 6 0 +
    2664 * bb u t 7 5 0 6 +
    15424 * bb u t 7 5 1 5 +
    36724 * bb u t 7 5 2 4 +
    45880 * bb u t 7 5 3 3 +
    31588 * bb u t 7 5 4 2 +
    11296 * bb u t 7 5 5 1 +
    1624 * bb u t 7 5 6 0 +
    1560 * bb u t 8 4 0 6 +
    8870 * bb u t 8 4 1 5 +
    (41259/2) * bb u t 8 4 2 4 +
    24948 * bb u t 8 4 3 3 +
    16398 * bb u t 8 4 4 2 +
    5480 * bb u t 8 4 5 1 +
    710 * bb u t 8 4 6 0 +
    640 * bb u t 9 3 0 6 +
    3544 * bb u t 9 3 1 5 +
    7974 * bb u t 9 3 2 4 +
    9200 * bb u t 9 3 3 3 +
    5640 * bb u t 9 3 4 2 +
    1696 * bb u t 9 3 5 1 +
    184 * bb u t 9 3 6 0 +
    174 * bb u t 10 2 0 6 +
    926 * bb u t 10 2 1 5 +
    1985 * bb u t 10 2 2 4 +
    2132 * bb u t 10 2 3 3 +
    (4687/4) * bb u t 10 2 4 2 +
    (603/2) * bb u t 10 2 5 1 +
    (51/2) * bb u t 10 2 6 0 +
    28 * bb u t 11 1 0 6 +
    140 * bb u t 11 1 1 5 +
    278 * bb u t 11 1 2 4 +
    264 * bb u t 11 1 3 3 +
    (239/2) * bb u t 11 1 4 2 +
    27 * bb u t 11 1 5 1 +
    3 * bb u t 11 1 6 0 +
    2 * bb u t 12 0 0 6 +
    9 * bb u t 12 0 1 5 +
    (31/2) * bb u t 12 0 2 4 +
    11 * bb u t 12 0 3 3 +
    (11/4) * bb u t 12 0 4 2 +
    (3/2) * bb u t 12 0 5 1 +
    (9/16) * bb u t 12 0 6 0

theorem opp_full_identity (u t : ℝ) :
    g_opposite u t = opp_full_bernstein u t := by
  unfold g_opposite opp_full_bernstein bb
  ring

theorem opp_full_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_opposite u t := by
  rw [opp_full_identity]
  have huc : 0 ≤ 1-u := by linarith
  have htc : 0 ≤ 1-t := by linarith
  unfold opp_full_bernstein bb
  positivity

theorem adjacent_unit_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ g_adjacent u t := by
  by_cases h : u ≤ 1/2
  · have hp := adj_left_nonneg (2*u) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring
  · have hp := adj_right_nonneg (2*u-1) t (by linarith) (by linarith) ht ht1
    convert hp using 1
    congr 1
    ring

theorem adjacent_triangle_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ padj u (u*t) := by
  rw [adjacent_triangle_identity]
  exact mul_nonneg (sq_nonneg u) (adjacent_unit_nonneg u t hu hu1 ht ht1)

theorem opposite_triangle_nonneg (u t : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ popp u (u*t) := by
  rw [opposite_triangle_identity]
  exact opp_full_nonneg u t hu hu1 ht ht1

theorem adjacent_symmetry (u v : ℝ) : padj u v=padj v u := by
  unfold padj lo
  ring

theorem opposite_symmetry (u v : ℝ) : popp u v=popp v u := by
  unfold popp lo hi
  ring

theorem triangle_to_ordered (p : ℝ → ℝ → ℝ)
    (hp : ∀ u t, 0 ≤ u → u ≤ 1 → 0 ≤ t → t ≤ 1 → 0 ≤ p u (u*t))
    (u v : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hvu : v ≤ u) :
    0 ≤ p u v := by
  by_cases hz : u=0
  · have hvz : v=0 := by linarith
    subst u
    subst v
    simpa using hp 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hz)
    have ht0 : 0 ≤ v/u := div_nonneg hv hu
    have ht1 : v/u ≤ 1 := (div_le_one hup).2 hvu
    have he : u*(v/u)=v := by field_simp
    have h := hp u (v/u) hu hu1 ht0 ht1
    rwa [he] at h

theorem square_from_triangle (p : ℝ → ℝ → ℝ)
    (hs : ∀ u v, p u v=p v u)
    (hp : ∀ u t, 0 ≤ u → u ≤ 1 → 0 ≤ t → t ≤ 1 → 0 ≤ p u (u*t))
    (u v : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ p u v := by
  rcases le_total v u with h | h
  · exact triangle_to_ordered p hp u v hu hu1 hv h
  · rw [hs u v]
    exact triangle_to_ordered p hp v u hv hv1 hu h

theorem adjacent_square_nonneg (u v : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ padj u v :=
  square_from_triangle padj adjacent_symmetry adjacent_triangle_nonneg u v hu hu1 hv hv1

theorem opposite_square_nonneg (u v : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ popp u v :=
  square_from_triangle popp opposite_symmetry opposite_triangle_nonneg u v hu hu1 hv hv1

theorem radical_enclosure (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    lo z ≤ Real.sqrt (1+z) ∧ Real.sqrt (1+z) ≤ hi z := by
  have hs0 := Real.sqrt_nonneg (1+z)
  have hs2 := Real.sq_sqrt (by linarith : 0 ≤ 1+z)
  have hzz : z^2 ≤ z := by nlinarith [mul_nonneg hz (by linarith : 0 ≤ 1-z)]
  have hl0 : 0 ≤ lo z := by unfold lo; nlinarith
  have hh0 : 0 ≤ hi z := by unfold hi; linarith
  have h8 : 0 ≤ 8-z := by linarith
  have hr : 0 ≤ z^3*(8-z)/64 := by positivity
  have hl := lower_square_identity z
  have hh := upper_square_identity z
  constructor <;> nlinarith [sq_nonneg z]

end
end KuramotoRound4Pair

#print axioms KuramotoRound4Pair.lower_square_identity
#print axioms KuramotoRound4Pair.upper_square_identity
#print axioms KuramotoRound4Pair.bernstein_basis_nonneg
#print axioms KuramotoRound4Pair.adjacent_triangle_identity
#print axioms KuramotoRound4Pair.opposite_triangle_identity
#print axioms KuramotoRound4Pair.adj_left_identity
#print axioms KuramotoRound4Pair.adj_left_nonneg
#print axioms KuramotoRound4Pair.adj_right_identity
#print axioms KuramotoRound4Pair.adj_right_nonneg
#print axioms KuramotoRound4Pair.opp_full_identity
#print axioms KuramotoRound4Pair.opp_full_nonneg
#print axioms KuramotoRound4Pair.adjacent_unit_nonneg
#print axioms KuramotoRound4Pair.adjacent_triangle_nonneg
#print axioms KuramotoRound4Pair.opposite_triangle_nonneg
#print axioms KuramotoRound4Pair.adjacent_symmetry
#print axioms KuramotoRound4Pair.opposite_symmetry
#print axioms KuramotoRound4Pair.triangle_to_ordered
#print axioms KuramotoRound4Pair.square_from_triangle
#print axioms KuramotoRound4Pair.adjacent_square_nonneg
#print axioms KuramotoRound4Pair.opposite_square_nonneg
#print axioms KuramotoRound4Pair.radical_enclosure
