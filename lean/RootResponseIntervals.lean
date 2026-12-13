import RootAlgebraicIntervals

namespace KuramotoCore.RootResponseIntervals
open RationalInterval

theorem h209 (q : ℝ)  : (6010747/10000000:ℝ)≤RootAlgebraicIntervals.e209 q ∧ RootAlgebraicIntervals.e209 q≤(6010747/10000000:ℝ) := by
  norm_num [RootAlgebraicIntervals.e209]

theorem h220 (q : ℝ)  : (-418247/5000000:ℝ)≤RootAlgebraicIntervals.e220 q ∧ RootAlgebraicIntervals.e220 q≤(-418247/5000000:ℝ) := by
  norm_num [RootAlgebraicIntervals.e220]

theorem h229 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (36710749472198203/250000000000000000:ℝ)≤RootAlgebraicIntervals.e229 q ∧ RootAlgebraicIntervals.e229 q≤(36710749517138213/250000000000000000:ℝ) := by
  change (36710749472198203/250000000000000000:ℝ)≤(RootAlgebraicIntervals.e205 q)*(RootAlgebraicIntervals.e209 q) ∧ (RootAlgebraicIntervals.e205 q)*(RootAlgebraicIntervals.e209 q)≤(36710749517138213/250000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h205 q hq) (h209 q) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h231 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-16974048804889777/100000000000000000:ℝ)≤RootAlgebraicIntervals.e231 q ∧ RootAlgebraicIntervals.e231 q≤(-4243512164552063/25000000000000000:ℝ) := by
  change (-16974048804889777/100000000000000000:ℝ)≤(RootAlgebraicIntervals.e228 q)*(RootAlgebraicIntervals.e207 q) ∧ (RootAlgebraicIntervals.e228 q)*(RootAlgebraicIntervals.e207 q)≤(-4243512164552063/25000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h228 q hq) (RootAlgebraicIntervals.h207 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h233 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-420953158277749269/500000000000000000:ℝ)≤RootAlgebraicIntervals.e233 q ∧ RootAlgebraicIntervals.e233 q≤(-168381262574188011/200000000000000000:ℝ) := by
  change (-420953158277749269/500000000000000000:ℝ)≤(RootAlgebraicIntervals.e207 q)*(RootAlgebraicIntervals.e209 q) ∧ (RootAlgebraicIntervals.e207 q)*(RootAlgebraicIntervals.e209 q)≤(-168381262574188011/200000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h207 q hq) (h209 q) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h234 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-16974048804889777/100000000000000000:ℝ)≤RootAlgebraicIntervals.e234 q ∧ RootAlgebraicIntervals.e234 q≤(-169740486582082521/1000000000000000000:ℝ) := by
  change (-16974048804889777/100000000000000000:ℝ)≤(RootAlgebraicIntervals.e232 q)*(RootAlgebraicIntervals.e205 q) ∧ (RootAlgebraicIntervals.e232 q)*(RootAlgebraicIntervals.e205 q)≤(-169740486582082521/1000000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h232 q hq) (RootAlgebraicIntervals.h205 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h236 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (36710749472198203/250000000000000000:ℝ)≤RootAlgebraicIntervals.e236 q ∧ RootAlgebraicIntervals.e236 q≤(36710749517138213/250000000000000000:ℝ) := by
  change (36710749472198203/250000000000000000:ℝ)≤(RootAlgebraicIntervals.e209 q)*(RootAlgebraicIntervals.e205 q) ∧ (RootAlgebraicIntervals.e209 q)*(RootAlgebraicIntervals.e205 q)≤(36710749517138213/250000000000000000:ℝ)
  exact mul_bounds (h209 q) (RootAlgebraicIntervals.h205 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h237 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-420953158277749269/500000000000000000:ℝ)≤RootAlgebraicIntervals.e237 q ∧ RootAlgebraicIntervals.e237 q≤(-168381262574188011/200000000000000000:ℝ) := by
  change (-420953158277749269/500000000000000000:ℝ)≤(RootAlgebraicIntervals.e209 q)*(RootAlgebraicIntervals.e207 q) ∧ (RootAlgebraicIntervals.e209 q)*(RootAlgebraicIntervals.e207 q)≤(-168381262574188011/200000000000000000:ℝ)
  exact mul_bounds (h209 q) (RootAlgebraicIntervals.h207 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h242 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-58816754808519519/500000000000000000:ℝ)≤RootAlgebraicIntervals.e242 q ∧ RootAlgebraicIntervals.e242 q≤(-117633509583657541/1000000000000000000:ℝ) := by
  change (-58816754808519519/500000000000000000:ℝ)≤(RootAlgebraicIntervals.e215 q)*(RootAlgebraicIntervals.e220 q) ∧ (RootAlgebraicIntervals.e215 q)*(RootAlgebraicIntervals.e220 q)≤(-117633509583657541/1000000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h215 q hq) (h220 q) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h244 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-5420051/50000000000000000:ℝ)≤RootAlgebraicIntervals.e244 q ∧ RootAlgebraicIntervals.e244 q≤(5420051/50000000000000000:ℝ) := by
  change (-5420051/50000000000000000:ℝ)≤(RootAlgebraicIntervals.e241 q)*(RootAlgebraicIntervals.e217 q) ∧ (RootAlgebraicIntervals.e241 q)*(RootAlgebraicIntervals.e217 q)≤(5420051/50000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h241 q hq) (RootAlgebraicIntervals.h217 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h245 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-996607196610619/1000000000000000:ℝ)≤RootAlgebraicIntervals.e245 q ∧ RootAlgebraicIntervals.e245 q≤(-19932143860765107/20000000000000000:ℝ) := by
  change (-996607196610619/1000000000000000:ℝ)≤(RootAlgebraicIntervals.e241 q)*(RootAlgebraicIntervals.e218 q) ∧ (RootAlgebraicIntervals.e241 q)*(RootAlgebraicIntervals.e218 q)≤(-19932143860765107/20000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h241 q hq) (RootAlgebraicIntervals.h218 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h247 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-3198751/250000000000000000:ℝ)≤RootAlgebraicIntervals.e247 q ∧ RootAlgebraicIntervals.e247 q≤(3198751/250000000000000000:ℝ) := by
  change (-3198751/250000000000000000:ℝ)≤(RootAlgebraicIntervals.e217 q)*(RootAlgebraicIntervals.e220 q) ∧ (RootAlgebraicIntervals.e217 q)*(RootAlgebraicIntervals.e220 q)≤(3198751/250000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h217 q hq) (h220 q) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h248 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-54200511/500000000000000000:ℝ)≤RootAlgebraicIntervals.e248 q ∧ RootAlgebraicIntervals.e248 q≤(54200511/500000000000000000:ℝ) := by
  change (-54200511/500000000000000000:ℝ)≤(RootAlgebraicIntervals.e246 q)*(RootAlgebraicIntervals.e215 q) ∧ (RootAlgebraicIntervals.e246 q)*(RootAlgebraicIntervals.e215 q)≤(54200511/500000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h246 q hq) (RootAlgebraicIntervals.h215 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h250 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-54200511/500000000000000000:ℝ)≤RootAlgebraicIntervals.e250 q ∧ RootAlgebraicIntervals.e250 q≤(54200511/500000000000000000:ℝ) := by
  change (-54200511/500000000000000000:ℝ)≤(RootAlgebraicIntervals.e246 q)*(RootAlgebraicIntervals.e218 q) ∧ (RootAlgebraicIntervals.e246 q)*(RootAlgebraicIntervals.e218 q)≤(54200511/500000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h246 q hq) (RootAlgebraicIntervals.h218 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h252 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (117633509583657541/1000000000000000000:ℝ)≤RootAlgebraicIntervals.e252 q ∧ RootAlgebraicIntervals.e252 q≤(58816754808519519/500000000000000000:ℝ) := by
  change (117633509583657541/1000000000000000000:ℝ)≤(RootAlgebraicIntervals.e218 q)*(RootAlgebraicIntervals.e220 q) ∧ (RootAlgebraicIntervals.e218 q)*(RootAlgebraicIntervals.e220 q)≤(58816754808519519/500000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h218 q hq) (h220 q) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h253 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-996607196610619/1000000000000000:ℝ)≤RootAlgebraicIntervals.e253 q ∧ RootAlgebraicIntervals.e253 q≤(-19932143860765107/20000000000000000:ℝ) := by
  change (-996607196610619/1000000000000000:ℝ)≤(RootAlgebraicIntervals.e251 q)*(RootAlgebraicIntervals.e215 q) ∧ (RootAlgebraicIntervals.e251 q)*(RootAlgebraicIntervals.e215 q)≤(-19932143860765107/20000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h251 q hq) (RootAlgebraicIntervals.h215 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h254 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-5420051/50000000000000000:ℝ)≤RootAlgebraicIntervals.e254 q ∧ RootAlgebraicIntervals.e254 q≤(5420051/50000000000000000:ℝ) := by
  change (-5420051/50000000000000000:ℝ)≤(RootAlgebraicIntervals.e251 q)*(RootAlgebraicIntervals.e217 q) ∧ (RootAlgebraicIntervals.e251 q)*(RootAlgebraicIntervals.e217 q)≤(5420051/50000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h251 q hq) (RootAlgebraicIntervals.h217 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h256 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-58816754808519519/500000000000000000:ℝ)≤RootAlgebraicIntervals.e256 q ∧ RootAlgebraicIntervals.e256 q≤(-117633509583657541/1000000000000000000:ℝ) := by
  change (-58816754808519519/500000000000000000:ℝ)≤(RootAlgebraicIntervals.e220 q)*(RootAlgebraicIntervals.e215 q) ∧ (RootAlgebraicIntervals.e220 q)*(RootAlgebraicIntervals.e215 q)≤(-117633509583657541/1000000000000000000:ℝ)
  exact mul_bounds (h220 q) (RootAlgebraicIntervals.h215 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h257 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-3198751/250000000000000000:ℝ)≤RootAlgebraicIntervals.e257 q ∧ RootAlgebraicIntervals.e257 q≤(3198751/250000000000000000:ℝ) := by
  change (-3198751/250000000000000000:ℝ)≤(RootAlgebraicIntervals.e220 q)*(RootAlgebraicIntervals.e217 q) ∧ (RootAlgebraicIntervals.e220 q)*(RootAlgebraicIntervals.e217 q)≤(3198751/250000000000000000:ℝ)
  exact mul_bounds (h220 q) (RootAlgebraicIntervals.h217 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h258 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (117633509583657541/1000000000000000000:ℝ)≤RootAlgebraicIntervals.e258 q ∧ RootAlgebraicIntervals.e258 q≤(58816754808519519/500000000000000000:ℝ) := by
  change (117633509583657541/1000000000000000000:ℝ)≤(RootAlgebraicIntervals.e220 q)*(RootAlgebraicIntervals.e218 q) ∧ (RootAlgebraicIntervals.e220 q)*(RootAlgebraicIntervals.e218 q)≤(58816754808519519/500000000000000000:ℝ)
  exact mul_bounds (h220 q) (RootAlgebraicIntervals.h218 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h1774 (q : ℝ)  : (2961249/5000000:ℝ)≤RootAlgebraicIntervals.e1774 q ∧ RootAlgebraicIntervals.e1774 q≤(2961249/5000000:ℝ) := by
  norm_num [RootAlgebraicIntervals.e1774]

theorem h1780 (q : ℝ)  : (-4027309/10000000:ℝ)≤RootAlgebraicIntervals.e1780 q ∧ RootAlgebraicIntervals.e1780 q≤(-4027309/10000000:ℝ) := by
  norm_num [RootAlgebraicIntervals.e1780]

theorem h1786 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (144687068231349557/1000000000000000000:ℝ)≤RootAlgebraicIntervals.e1786 q ∧ RootAlgebraicIntervals.e1786 q≤(144687068408470383/1000000000000000000:ℝ) := by
  change (144687068231349557/1000000000000000000:ℝ)≤(RootAlgebraicIntervals.e205 q)*(RootAlgebraicIntervals.e1774 q) ∧ (RootAlgebraicIntervals.e205 q)*(RootAlgebraicIntervals.e1774 q)≤(144687068408470383/1000000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h205 q hq) (h1774 q) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h1787 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-829545558312021281/1000000000000000000:ℝ)≤RootAlgebraicIntervals.e1787 q ∧ RootAlgebraicIntervals.e1787 q≤(-829545554681559003/1000000000000000000:ℝ) := by
  change (-829545558312021281/1000000000000000000:ℝ)≤(RootAlgebraicIntervals.e207 q)*(RootAlgebraicIntervals.e1774 q) ∧ (RootAlgebraicIntervals.e207 q)*(RootAlgebraicIntervals.e1774 q)≤(-829545554681559003/1000000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h207 q hq) (h1774 q) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h1788 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (144687068231349557/1000000000000000000:ℝ)≤RootAlgebraicIntervals.e1788 q ∧ RootAlgebraicIntervals.e1788 q≤(144687068408470383/1000000000000000000:ℝ) := by
  change (144687068231349557/1000000000000000000:ℝ)≤(RootAlgebraicIntervals.e1774 q)*(RootAlgebraicIntervals.e205 q) ∧ (RootAlgebraicIntervals.e1774 q)*(RootAlgebraicIntervals.e205 q)≤(144687068408470383/1000000000000000000:ℝ)
  exact mul_bounds (h1774 q) (RootAlgebraicIntervals.h205 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h1789 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-829545558312021281/1000000000000000000:ℝ)≤RootAlgebraicIntervals.e1789 q ∧ RootAlgebraicIntervals.e1789 q≤(-829545554681559003/1000000000000000000:ℝ) := by
  change (-829545558312021281/1000000000000000000:ℝ)≤(RootAlgebraicIntervals.e1774 q)*(RootAlgebraicIntervals.e207 q) ∧ (RootAlgebraicIntervals.e1774 q)*(RootAlgebraicIntervals.e207 q)≤(-829545554681559003/1000000000000000000:ℝ)
  exact mul_bounds (h1774 q) (RootAlgebraicIntervals.h207 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h1790 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-141586936661317317/250000000000000000:ℝ)≤RootAlgebraicIntervals.e1790 q ∧ RootAlgebraicIntervals.e1790 q≤(-283173873242276853/500000000000000000:ℝ) := by
  change (-141586936661317317/250000000000000000:ℝ)≤(RootAlgebraicIntervals.e215 q)*(RootAlgebraicIntervals.e1780 q) ∧ (RootAlgebraicIntervals.e215 q)*(RootAlgebraicIntervals.e1780 q)≤(-283173873242276853/500000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h215 q hq) (h1780 q) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h1791 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-15400419/250000000000000000:ℝ)≤RootAlgebraicIntervals.e1791 q ∧ RootAlgebraicIntervals.e1791 q≤(15400419/250000000000000000:ℝ) := by
  change (-15400419/250000000000000000:ℝ)≤(RootAlgebraicIntervals.e217 q)*(RootAlgebraicIntervals.e1780 q) ∧ (RootAlgebraicIntervals.e217 q)*(RootAlgebraicIntervals.e1780 q)≤(15400419/250000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h217 q hq) (h1780 q) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h1792 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (283173873242276853/500000000000000000:ℝ)≤RootAlgebraicIntervals.e1792 q ∧ RootAlgebraicIntervals.e1792 q≤(141586936661317317/250000000000000000:ℝ) := by
  change (283173873242276853/500000000000000000:ℝ)≤(RootAlgebraicIntervals.e218 q)*(RootAlgebraicIntervals.e1780 q) ∧ (RootAlgebraicIntervals.e218 q)*(RootAlgebraicIntervals.e1780 q)≤(141586936661317317/250000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h218 q hq) (h1780 q) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h1793 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-141586936661317317/250000000000000000:ℝ)≤RootAlgebraicIntervals.e1793 q ∧ RootAlgebraicIntervals.e1793 q≤(-283173873242276853/500000000000000000:ℝ) := by
  change (-141586936661317317/250000000000000000:ℝ)≤(RootAlgebraicIntervals.e1780 q)*(RootAlgebraicIntervals.e215 q) ∧ (RootAlgebraicIntervals.e1780 q)*(RootAlgebraicIntervals.e215 q)≤(-283173873242276853/500000000000000000:ℝ)
  exact mul_bounds (h1780 q) (RootAlgebraicIntervals.h215 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h1794 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-15400419/250000000000000000:ℝ)≤RootAlgebraicIntervals.e1794 q ∧ RootAlgebraicIntervals.e1794 q≤(15400419/250000000000000000:ℝ) := by
  change (-15400419/250000000000000000:ℝ)≤(RootAlgebraicIntervals.e1780 q)*(RootAlgebraicIntervals.e217 q) ∧ (RootAlgebraicIntervals.e1780 q)*(RootAlgebraicIntervals.e217 q)≤(15400419/250000000000000000:ℝ)
  exact mul_bounds (h1780 q) (RootAlgebraicIntervals.h217 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h1795 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (283173873242276853/500000000000000000:ℝ)≤RootAlgebraicIntervals.e1795 q ∧ RootAlgebraicIntervals.e1795 q≤(141586936661317317/250000000000000000:ℝ) := by
  change (283173873242276853/500000000000000000:ℝ)≤(RootAlgebraicIntervals.e1780 q)*(RootAlgebraicIntervals.e218 q) ∧ (RootAlgebraicIntervals.e1780 q)*(RootAlgebraicIntervals.e218 q)≤(141586936661317317/250000000000000000:ℝ)
  exact mul_bounds (h1780 q) (RootAlgebraicIntervals.h218 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h3121 (q : ℝ)  : (39229/2000000:ℝ)≤RootAlgebraicIntervals.e3121 q ∧ RootAlgebraicIntervals.e3121 q≤(39229/2000000:ℝ) := by
  norm_num [RootAlgebraicIntervals.e3121]

theorem h3129 (q : ℝ)  : (-6028227/10000000:ℝ)≤RootAlgebraicIntervals.e3129 q ∧ RootAlgebraicIntervals.e3129 q≤(-6028227/10000000:ℝ) := by
  norm_num [RootAlgebraicIntervals.e3129]

theorem h3137 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-375029/125000000000000000:ℝ)≤RootAlgebraicIntervals.e3137 q ∧ RootAlgebraicIntervals.e3137 q≤(375029/125000000000000000:ℝ) := by
  change (-375029/125000000000000000:ℝ)≤(RootAlgebraicIntervals.e3120 q)*(RootAlgebraicIntervals.e3121 q) ∧ (RootAlgebraicIntervals.e3120 q)*(RootAlgebraicIntervals.e3121 q)≤(375029/125000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h3120 q hq) (h3121 q) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h3139 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-54200511/500000000000000000:ℝ)≤RootAlgebraicIntervals.e3139 q ∧ RootAlgebraicIntervals.e3139 q≤(54200511/500000000000000000:ℝ) := by
  change (-54200511/500000000000000000:ℝ)≤(RootAlgebraicIntervals.e3136 q)*(RootAlgebraicIntervals.e218 q) ∧ (RootAlgebraicIntervals.e3136 q)*(RootAlgebraicIntervals.e218 q)≤(54200511/500000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h3136 q hq) (RootAlgebraicIntervals.h218 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h3140 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-54200511/500000000000000000:ℝ)≤RootAlgebraicIntervals.e3140 q ∧ RootAlgebraicIntervals.e3140 q≤(54200511/500000000000000000:ℝ) := by
  change (-54200511/500000000000000000:ℝ)≤(RootAlgebraicIntervals.e3136 q)*(RootAlgebraicIntervals.e215 q) ∧ (RootAlgebraicIntervals.e3136 q)*(RootAlgebraicIntervals.e215 q)≤(54200511/500000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h3136 q hq) (RootAlgebraicIntervals.h215 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h3141 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-27583251934663157/1000000000000000000:ℝ)≤RootAlgebraicIntervals.e3141 q ∧ RootAlgebraicIntervals.e3141 q≤(-27583251926835707/1000000000000000000:ℝ) := by
  change (-27583251934663157/1000000000000000000:ℝ)≤(RootAlgebraicIntervals.e218 q)*(RootAlgebraicIntervals.e3121 q) ∧ (RootAlgebraicIntervals.e218 q)*(RootAlgebraicIntervals.e3121 q)≤(-27583251926835707/1000000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h218 q hq) (h3121 q) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h3142 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-5420051/50000000000000000:ℝ)≤RootAlgebraicIntervals.e3142 q ∧ RootAlgebraicIntervals.e3142 q≤(5420051/50000000000000000:ℝ) := by
  change (-5420051/50000000000000000:ℝ)≤(RootAlgebraicIntervals.e251 q)*(RootAlgebraicIntervals.e3120 q) ∧ (RootAlgebraicIntervals.e251 q)*(RootAlgebraicIntervals.e3120 q)≤(5420051/50000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h251 q hq) (RootAlgebraicIntervals.h3120 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h3143 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-375029/125000000000000000:ℝ)≤RootAlgebraicIntervals.e3143 q ∧ RootAlgebraicIntervals.e3143 q≤(375029/125000000000000000:ℝ) := by
  change (-375029/125000000000000000:ℝ)≤(RootAlgebraicIntervals.e3121 q)*(RootAlgebraicIntervals.e3120 q) ∧ (RootAlgebraicIntervals.e3121 q)*(RootAlgebraicIntervals.e3120 q)≤(375029/125000000000000000:ℝ)
  exact mul_bounds (h3121 q) (RootAlgebraicIntervals.h3120 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h3144 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-27583251934663157/1000000000000000000:ℝ)≤RootAlgebraicIntervals.e3144 q ∧ RootAlgebraicIntervals.e3144 q≤(-27583251926835707/1000000000000000000:ℝ) := by
  change (-27583251934663157/1000000000000000000:ℝ)≤(RootAlgebraicIntervals.e3121 q)*(RootAlgebraicIntervals.e218 q) ∧ (RootAlgebraicIntervals.e3121 q)*(RootAlgebraicIntervals.e218 q)≤(-27583251926835707/1000000000000000000:ℝ)
  exact mul_bounds (h3121 q) (RootAlgebraicIntervals.h218 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h3145 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (27583251926835707/1000000000000000000:ℝ)≤RootAlgebraicIntervals.e3145 q ∧ RootAlgebraicIntervals.e3145 q≤(27583251934663157/1000000000000000000:ℝ) := by
  change (27583251926835707/1000000000000000000:ℝ)≤(RootAlgebraicIntervals.e3121 q)*(RootAlgebraicIntervals.e215 q) ∧ (RootAlgebraicIntervals.e3121 q)*(RootAlgebraicIntervals.e215 q)≤(27583251934663157/1000000000000000000:ℝ)
  exact mul_bounds (h3121 q) (RootAlgebraicIntervals.h215 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h3146 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (27583251926835707/1000000000000000000:ℝ)≤RootAlgebraicIntervals.e3146 q ∧ RootAlgebraicIntervals.e3146 q≤(27583251934663157/1000000000000000000:ℝ) := by
  change (27583251926835707/1000000000000000000:ℝ)≤(RootAlgebraicIntervals.e215 q)*(RootAlgebraicIntervals.e3121 q) ∧ (RootAlgebraicIntervals.e215 q)*(RootAlgebraicIntervals.e3121 q)≤(27583251934663157/1000000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h215 q hq) (h3121 q) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h3147 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-5420051/50000000000000000:ℝ)≤RootAlgebraicIntervals.e3147 q ∧ RootAlgebraicIntervals.e3147 q≤(5420051/50000000000000000:ℝ) := by
  change (-5420051/50000000000000000:ℝ)≤(RootAlgebraicIntervals.e241 q)*(RootAlgebraicIntervals.e3120 q) ∧ (RootAlgebraicIntervals.e241 q)*(RootAlgebraicIntervals.e3120 q)≤(5420051/50000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h241 q hq) (RootAlgebraicIntervals.h3120 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h3151 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-844354684855377091/1000000000000000000:ℝ)≤RootAlgebraicIntervals.e3151 q ∧ RootAlgebraicIntervals.e3151 q≤(-422177340580051727/500000000000000000:ℝ) := by
  change (-844354684855377091/1000000000000000000:ℝ)≤(RootAlgebraicIntervals.e3128 q)*(RootAlgebraicIntervals.e3129 q) ∧ (RootAlgebraicIntervals.e3128 q)*(RootAlgebraicIntervals.e3129 q)≤(-422177340580051727/500000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h3128 q hq) (h3129 q) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h3153 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-16974048804889777/100000000000000000:ℝ)≤RootAlgebraicIntervals.e3153 q ∧ RootAlgebraicIntervals.e3153 q≤(-169740486582082521/1000000000000000000:ℝ) := by
  change (-16974048804889777/100000000000000000:ℝ)≤(RootAlgebraicIntervals.e3150 q)*(RootAlgebraicIntervals.e196 q) ∧ (RootAlgebraicIntervals.e3150 q)*(RootAlgebraicIntervals.e196 q)≤(-169740486582082521/1000000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h3150 q hq) (RootAlgebraicIntervals.h196 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h3155 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (36817508898401639/250000000000000000:ℝ)≤RootAlgebraicIntervals.e3155 q ∧ RootAlgebraicIntervals.e3155 q≤(147270035773889361/1000000000000000000:ℝ) := by
  change (36817508898401639/250000000000000000:ℝ)≤(RootAlgebraicIntervals.e196 q)*(RootAlgebraicIntervals.e3129 q) ∧ (RootAlgebraicIntervals.e196 q)*(RootAlgebraicIntervals.e3129 q)≤(147270035773889361/1000000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h196 q hq) (h3129 q) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h3156 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-16974048804889777/100000000000000000:ℝ)≤RootAlgebraicIntervals.e3156 q ∧ RootAlgebraicIntervals.e3156 q≤(-4243512164552063/25000000000000000:ℝ) := by
  change (-16974048804889777/100000000000000000:ℝ)≤(RootAlgebraicIntervals.e3154 q)*(RootAlgebraicIntervals.e3128 q) ∧ (RootAlgebraicIntervals.e3154 q)*(RootAlgebraicIntervals.e3128 q)≤(-4243512164552063/25000000000000000:ℝ)
  exact mul_bounds (RootAlgebraicIntervals.h3154 q hq) (RootAlgebraicIntervals.h3128 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h3158 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (-844354684855377091/1000000000000000000:ℝ)≤RootAlgebraicIntervals.e3158 q ∧ RootAlgebraicIntervals.e3158 q≤(-422177340580051727/500000000000000000:ℝ) := by
  change (-844354684855377091/1000000000000000000:ℝ)≤(RootAlgebraicIntervals.e3129 q)*(RootAlgebraicIntervals.e3128 q) ∧ (RootAlgebraicIntervals.e3129 q)*(RootAlgebraicIntervals.e3128 q)≤(-422177340580051727/500000000000000000:ℝ)
  exact mul_bounds (h3129 q) (RootAlgebraicIntervals.h3128 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem h3159 (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) : (36817508898401639/250000000000000000:ℝ)≤RootAlgebraicIntervals.e3159 q ∧ RootAlgebraicIntervals.e3159 q≤(147270035773889361/1000000000000000000:ℝ) := by
  change (36817508898401639/250000000000000000:ℝ)≤(RootAlgebraicIntervals.e3129 q)*(RootAlgebraicIntervals.e196 q) ∧ (RootAlgebraicIntervals.e3129 q)*(RootAlgebraicIntervals.e196 q)≤(147270035773889361/1000000000000000000:ℝ)
  exact mul_bounds (h3129 q) (RootAlgebraicIntervals.h196 q hq) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end KuramotoCore.RootResponseIntervals
#print axioms KuramotoCore.RootResponseIntervals.h3159
