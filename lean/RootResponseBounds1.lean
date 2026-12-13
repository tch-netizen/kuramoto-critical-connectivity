import RootStrayIdentities1
import RootResponseIntervals

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootResponseBounds1
open RootMass1

theorem cos_vertex_entry_bound (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) (i j : Fin 5) : |cosMatrix q v i j|≤2 := by
  fin_cases v
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e1674 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1674]
      · change |RootAlgebraicIntervals.e1675 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1675]
      · change |RootAlgebraicIntervals.e1676 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1676]
      · change |RootAlgebraicIntervals.e1677 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1677]
      · change |RootAlgebraicIntervals.e1678 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1678]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1675 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1675]
      · change |RootAlgebraicIntervals.e1679 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1679]
      · change |RootAlgebraicIntervals.e1680 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1680]
      · change |RootAlgebraicIntervals.e1681 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1681]
      · change |RootAlgebraicIntervals.e1682 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1682]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1676 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1676]
      · change |RootAlgebraicIntervals.e1680 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1680]
      · change |RootAlgebraicIntervals.e1683 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1683]
      · change |RootAlgebraicIntervals.e1684 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1684]
      · change |RootAlgebraicIntervals.e1685 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1685]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1677 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1677]
      · change |RootAlgebraicIntervals.e1681 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1681]
      · change |RootAlgebraicIntervals.e1684 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1684]
      · change |RootAlgebraicIntervals.e1686 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1686]
      · change |RootAlgebraicIntervals.e1687 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1687]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1678 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1678]
      · change |RootAlgebraicIntervals.e1682 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1682]
      · change |RootAlgebraicIntervals.e1685 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1685]
      · change |RootAlgebraicIntervals.e1687 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1687]
      · change |RootAlgebraicIntervals.e1688 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1688]
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e1730 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1730]
      · change |RootAlgebraicIntervals.e1731 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1731]
      · change |RootAlgebraicIntervals.e1732 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1732]
      · change |RootAlgebraicIntervals.e1733 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1733]
      · change |RootAlgebraicIntervals.e1734 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1734]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1731 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1731]
      · change |RootAlgebraicIntervals.e1735 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1735]
      · change |RootAlgebraicIntervals.e1736 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1736]
      · change |RootAlgebraicIntervals.e1737 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1737]
      · change |RootAlgebraicIntervals.e1738 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1738]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1732 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1732]
      · change |RootAlgebraicIntervals.e1736 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1736]
      · change |RootAlgebraicIntervals.e1739 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1739]
      · change |RootAlgebraicIntervals.e1740 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1740]
      · change |RootAlgebraicIntervals.e1741 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1741]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1733 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1733]
      · change |RootAlgebraicIntervals.e1737 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1737]
      · change |RootAlgebraicIntervals.e1740 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1740]
      · change |RootAlgebraicIntervals.e1742 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1742]
      · change |RootAlgebraicIntervals.e1743 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1743]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1734 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1734]
      · change |RootAlgebraicIntervals.e1738 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1738]
      · change |RootAlgebraicIntervals.e1741 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1741]
      · change |RootAlgebraicIntervals.e1743 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1743]
      · change |RootAlgebraicIntervals.e1744 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1744]
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e208 q|≤2
        have h := RootAlgebraicIntervals.h208 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e226 q|≤2
        have h := RootAlgebraicIntervals.h226 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e227 q|≤2
        have h := RootAlgebraicIntervals.h227 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e226 q|≤2
        have h := RootAlgebraicIntervals.h226 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e1774 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1774]
    · fin_cases j
      · change |RootAlgebraicIntervals.e228 q|≤2
        have h := RootAlgebraicIntervals.h228 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e230 q|≤2
        have h := RootAlgebraicIntervals.h230 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e231 q|≤2
        have h := RootResponseIntervals.h231 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e230 q|≤2
        have h := RootAlgebraicIntervals.h230 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e1786 q|≤2
        have h := RootResponseIntervals.h1786 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e232 q|≤2
        have h := RootAlgebraicIntervals.h232 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e234 q|≤2
        have h := RootResponseIntervals.h234 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e235 q|≤2
        have h := RootAlgebraicIntervals.h235 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e234 q|≤2
        have h := RootResponseIntervals.h234 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e1787 q|≤2
        have h := RootResponseIntervals.h1787 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e228 q|≤2
        have h := RootAlgebraicIntervals.h228 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e230 q|≤2
        have h := RootAlgebraicIntervals.h230 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e231 q|≤2
        have h := RootResponseIntervals.h231 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e230 q|≤2
        have h := RootAlgebraicIntervals.h230 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e1786 q|≤2
        have h := RootResponseIntervals.h1786 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1774 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1774]
      · change |RootAlgebraicIntervals.e1788 q|≤2
        have h := RootResponseIntervals.h1788 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e1789 q|≤2
        have h := RootResponseIntervals.h1789 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e1788 q|≤2
        have h := RootResponseIntervals.h1788 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e1775 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1775]
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e1843 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1843]
      · change |RootAlgebraicIntervals.e1844 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1844]
      · change |RootAlgebraicIntervals.e1845 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1845]
      · change |RootAlgebraicIntervals.e1846 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1846]
      · change |RootAlgebraicIntervals.e1847 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1847]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1844 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1844]
      · change |RootAlgebraicIntervals.e1848 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1848]
      · change |RootAlgebraicIntervals.e1849 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1849]
      · change |RootAlgebraicIntervals.e1850 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1850]
      · change |RootAlgebraicIntervals.e1851 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1851]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1845 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1845]
      · change |RootAlgebraicIntervals.e1849 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1849]
      · change |RootAlgebraicIntervals.e1852 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1852]
      · change |RootAlgebraicIntervals.e1853 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1853]
      · change |RootAlgebraicIntervals.e1854 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1854]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1846 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1846]
      · change |RootAlgebraicIntervals.e1850 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1850]
      · change |RootAlgebraicIntervals.e1853 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1853]
      · change |RootAlgebraicIntervals.e1855 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1855]
      · change |RootAlgebraicIntervals.e1856 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1856]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1847 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1847]
      · change |RootAlgebraicIntervals.e1851 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1851]
      · change |RootAlgebraicIntervals.e1854 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1854]
      · change |RootAlgebraicIntervals.e1856 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1856]
      · change |RootAlgebraicIntervals.e1857 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1857]

theorem cos_vertex_column_bound (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) (i : Fin 5) : |cosMatrix q v i 0|≤1 := by
  fin_cases v
  · fin_cases i
    · change |RootAlgebraicIntervals.e1674 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1674]
    · change |RootAlgebraicIntervals.e1675 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1675]
    · change |RootAlgebraicIntervals.e1676 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1676]
    · change |RootAlgebraicIntervals.e1677 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1677]
    · change |RootAlgebraicIntervals.e1678 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1678]
  · fin_cases i
    · change |RootAlgebraicIntervals.e1730 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1730]
    · change |RootAlgebraicIntervals.e1731 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1731]
    · change |RootAlgebraicIntervals.e1732 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1732]
    · change |RootAlgebraicIntervals.e1733 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1733]
    · change |RootAlgebraicIntervals.e1734 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1734]
  · fin_cases i
    · change |RootAlgebraicIntervals.e208 q|≤1
      have h := RootAlgebraicIntervals.h208 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e228 q|≤1
      have h := RootAlgebraicIntervals.h228 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e232 q|≤1
      have h := RootAlgebraicIntervals.h232 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e228 q|≤1
      have h := RootAlgebraicIntervals.h228 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e1774 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1774]
  · fin_cases i
    · change |RootAlgebraicIntervals.e1843 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1843]
    · change |RootAlgebraicIntervals.e1844 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1844]
    · change |RootAlgebraicIntervals.e1845 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1845]
    · change |RootAlgebraicIntervals.e1846 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1846]
    · change |RootAlgebraicIntervals.e1847 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1847]

theorem cos_vertex_row_bound (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) (j : Fin 5) : |cosMatrix q v 0 j|≤1 := by
  fin_cases v
  · fin_cases j
    · change |RootAlgebraicIntervals.e1674 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1674]
    · change |RootAlgebraicIntervals.e1675 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1675]
    · change |RootAlgebraicIntervals.e1676 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1676]
    · change |RootAlgebraicIntervals.e1677 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1677]
    · change |RootAlgebraicIntervals.e1678 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1678]
  · fin_cases j
    · change |RootAlgebraicIntervals.e1730 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1730]
    · change |RootAlgebraicIntervals.e1731 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1731]
    · change |RootAlgebraicIntervals.e1732 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1732]
    · change |RootAlgebraicIntervals.e1733 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1733]
    · change |RootAlgebraicIntervals.e1734 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1734]
  · fin_cases j
    · change |RootAlgebraicIntervals.e208 q|≤1
      have h := RootAlgebraicIntervals.h208 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e226 q|≤1
      have h := RootAlgebraicIntervals.h226 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e227 q|≤1
      have h := RootAlgebraicIntervals.h227 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e226 q|≤1
      have h := RootAlgebraicIntervals.h226 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e1774 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1774]
  · fin_cases j
    · change |RootAlgebraicIntervals.e1843 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1843]
    · change |RootAlgebraicIntervals.e1844 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1844]
    · change |RootAlgebraicIntervals.e1845 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1845]
    · change |RootAlgebraicIntervals.e1846 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1846]
    · change |RootAlgebraicIntervals.e1847 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1847]

theorem sin_vertex_entry_bound (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) (i j : Fin 5) : |sinMatrix q v i j|≤2 := by
  fin_cases v
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e1689 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1689]
      · change |RootAlgebraicIntervals.e1690 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1690]
      · change |RootAlgebraicIntervals.e1691 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1691]
      · change |RootAlgebraicIntervals.e1692 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1692]
      · change |RootAlgebraicIntervals.e1693 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1693]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1690 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1690]
      · change |RootAlgebraicIntervals.e1694 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1694]
      · change |RootAlgebraicIntervals.e1695 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1695]
      · change |RootAlgebraicIntervals.e1696 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1696]
      · change |RootAlgebraicIntervals.e1697 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1697]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1691 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1691]
      · change |RootAlgebraicIntervals.e1695 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1695]
      · change |RootAlgebraicIntervals.e1698 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1698]
      · change |RootAlgebraicIntervals.e1699 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1699]
      · change |RootAlgebraicIntervals.e1700 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1700]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1692 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1692]
      · change |RootAlgebraicIntervals.e1696 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1696]
      · change |RootAlgebraicIntervals.e1699 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1699]
      · change |RootAlgebraicIntervals.e1701 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1701]
      · change |RootAlgebraicIntervals.e1702 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1702]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1693 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1693]
      · change |RootAlgebraicIntervals.e1697 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1697]
      · change |RootAlgebraicIntervals.e1700 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1700]
      · change |RootAlgebraicIntervals.e1702 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1702]
      · change |RootAlgebraicIntervals.e1703 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1703]
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e1745 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1745]
      · change |RootAlgebraicIntervals.e1746 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1746]
      · change |RootAlgebraicIntervals.e1747 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1747]
      · change |RootAlgebraicIntervals.e1748 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1748]
      · change |RootAlgebraicIntervals.e1749 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1749]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1746 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1746]
      · change |RootAlgebraicIntervals.e1750 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1750]
      · change |RootAlgebraicIntervals.e1751 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1751]
      · change |RootAlgebraicIntervals.e1752 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1752]
      · change |RootAlgebraicIntervals.e1753 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1753]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1747 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1747]
      · change |RootAlgebraicIntervals.e1751 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1751]
      · change |RootAlgebraicIntervals.e1754 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1754]
      · change |RootAlgebraicIntervals.e1755 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1755]
      · change |RootAlgebraicIntervals.e1756 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1756]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1748 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1748]
      · change |RootAlgebraicIntervals.e1752 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1752]
      · change |RootAlgebraicIntervals.e1755 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1755]
      · change |RootAlgebraicIntervals.e1757 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1757]
      · change |RootAlgebraicIntervals.e1758 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1758]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1749 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1749]
      · change |RootAlgebraicIntervals.e1753 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1753]
      · change |RootAlgebraicIntervals.e1756 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1756]
      · change |RootAlgebraicIntervals.e1758 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1758]
      · change |RootAlgebraicIntervals.e1759 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1759]
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e219 q|≤2
        have h := RootAlgebraicIntervals.h219 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e238 q|≤2
        have h := RootAlgebraicIntervals.h238 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e239 q|≤2
        have h := RootAlgebraicIntervals.h239 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e240 q|≤2
        have h := RootAlgebraicIntervals.h240 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e1780 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1780]
    · fin_cases j
      · change |RootAlgebraicIntervals.e241 q|≤2
        have h := RootAlgebraicIntervals.h241 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e243 q|≤2
        have h := RootAlgebraicIntervals.h243 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e244 q|≤2
        have h := RootResponseIntervals.h244 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e245 q|≤2
        have h := RootResponseIntervals.h245 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e1790 q|≤2
        have h := RootResponseIntervals.h1790 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e246 q|≤2
        have h := RootAlgebraicIntervals.h246 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e248 q|≤2
        have h := RootResponseIntervals.h248 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e249 q|≤2
        have h := RootAlgebraicIntervals.h249 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e250 q|≤2
        have h := RootResponseIntervals.h250 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e1791 q|≤2
        have h := RootResponseIntervals.h1791 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e251 q|≤2
        have h := RootAlgebraicIntervals.h251 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e253 q|≤2
        have h := RootResponseIntervals.h253 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e254 q|≤2
        have h := RootResponseIntervals.h254 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e255 q|≤2
        have h := RootAlgebraicIntervals.h255 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e1792 q|≤2
        have h := RootResponseIntervals.h1792 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1780 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1780]
      · change |RootAlgebraicIntervals.e1793 q|≤2
        have h := RootResponseIntervals.h1793 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e1794 q|≤2
        have h := RootResponseIntervals.h1794 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e1795 q|≤2
        have h := RootResponseIntervals.h1795 q hq
        apply abs_le.mpr
        constructor <;> linarith only [h.1,h.2]
      · change |RootAlgebraicIntervals.e1781 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1781]
  · fin_cases i
    · fin_cases j
      · change |RootAlgebraicIntervals.e1858 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1858]
      · change |RootAlgebraicIntervals.e1859 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1859]
      · change |RootAlgebraicIntervals.e1860 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1860]
      · change |RootAlgebraicIntervals.e1861 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1861]
      · change |RootAlgebraicIntervals.e1862 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1862]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1859 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1859]
      · change |RootAlgebraicIntervals.e1863 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1863]
      · change |RootAlgebraicIntervals.e1864 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1864]
      · change |RootAlgebraicIntervals.e1865 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1865]
      · change |RootAlgebraicIntervals.e1866 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1866]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1860 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1860]
      · change |RootAlgebraicIntervals.e1864 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1864]
      · change |RootAlgebraicIntervals.e1867 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1867]
      · change |RootAlgebraicIntervals.e1868 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1868]
      · change |RootAlgebraicIntervals.e1869 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1869]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1861 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1861]
      · change |RootAlgebraicIntervals.e1865 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1865]
      · change |RootAlgebraicIntervals.e1868 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1868]
      · change |RootAlgebraicIntervals.e1870 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1870]
      · change |RootAlgebraicIntervals.e1871 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1871]
    · fin_cases j
      · change |RootAlgebraicIntervals.e1862 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1862]
      · change |RootAlgebraicIntervals.e1866 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1866]
      · change |RootAlgebraicIntervals.e1869 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1869]
      · change |RootAlgebraicIntervals.e1871 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1871]
      · change |RootAlgebraicIntervals.e1872 q|≤2
        apply abs_le.mpr
        norm_num [RootAlgebraicIntervals.e1872]

theorem sin_vertex_column_bound (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) (i : Fin 5) : |sinMatrix q v i 0|≤1 := by
  fin_cases v
  · fin_cases i
    · change |RootAlgebraicIntervals.e1689 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1689]
    · change |RootAlgebraicIntervals.e1690 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1690]
    · change |RootAlgebraicIntervals.e1691 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1691]
    · change |RootAlgebraicIntervals.e1692 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1692]
    · change |RootAlgebraicIntervals.e1693 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1693]
  · fin_cases i
    · change |RootAlgebraicIntervals.e1745 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1745]
    · change |RootAlgebraicIntervals.e1746 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1746]
    · change |RootAlgebraicIntervals.e1747 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1747]
    · change |RootAlgebraicIntervals.e1748 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1748]
    · change |RootAlgebraicIntervals.e1749 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1749]
  · fin_cases i
    · change |RootAlgebraicIntervals.e219 q|≤1
      have h := RootAlgebraicIntervals.h219 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e241 q|≤1
      have h := RootAlgebraicIntervals.h241 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e246 q|≤1
      have h := RootAlgebraicIntervals.h246 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e251 q|≤1
      have h := RootAlgebraicIntervals.h251 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e1780 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1780]
  · fin_cases i
    · change |RootAlgebraicIntervals.e1858 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1858]
    · change |RootAlgebraicIntervals.e1859 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1859]
    · change |RootAlgebraicIntervals.e1860 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1860]
    · change |RootAlgebraicIntervals.e1861 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1861]
    · change |RootAlgebraicIntervals.e1862 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1862]

theorem sin_vertex_row_bound (q : ℝ) (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) (j : Fin 5) : |sinMatrix q v 0 j|≤1 := by
  fin_cases v
  · fin_cases j
    · change |RootAlgebraicIntervals.e1689 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1689]
    · change |RootAlgebraicIntervals.e1690 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1690]
    · change |RootAlgebraicIntervals.e1691 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1691]
    · change |RootAlgebraicIntervals.e1692 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1692]
    · change |RootAlgebraicIntervals.e1693 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1693]
  · fin_cases j
    · change |RootAlgebraicIntervals.e1745 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1745]
    · change |RootAlgebraicIntervals.e1746 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1746]
    · change |RootAlgebraicIntervals.e1747 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1747]
    · change |RootAlgebraicIntervals.e1748 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1748]
    · change |RootAlgebraicIntervals.e1749 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1749]
  · fin_cases j
    · change |RootAlgebraicIntervals.e219 q|≤1
      have h := RootAlgebraicIntervals.h219 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e238 q|≤1
      have h := RootAlgebraicIntervals.h238 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e239 q|≤1
      have h := RootAlgebraicIntervals.h239 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e240 q|≤1
      have h := RootAlgebraicIntervals.h240 q hq
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2]
    · change |RootAlgebraicIntervals.e1780 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1780]
  · fin_cases j
    · change |RootAlgebraicIntervals.e1858 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1858]
    · change |RootAlgebraicIntervals.e1859 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1859]
    · change |RootAlgebraicIntervals.e1860 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1860]
    · change |RootAlgebraicIntervals.e1861 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1861]
    · change |RootAlgebraicIntervals.e1862 q|≤1
      apply abs_le.mpr
      norm_num [RootAlgebraicIntervals.e1862]

end KuramotoCore.QuarterKernel.RootResponseBounds1
#print axioms KuramotoCore.QuarterKernel.RootResponseBounds1.cos_vertex_entry_bound
#print axioms KuramotoCore.QuarterKernel.RootResponseBounds1.cos_vertex_column_bound
#print axioms KuramotoCore.QuarterKernel.RootResponseBounds1.cos_vertex_row_bound
#print axioms KuramotoCore.QuarterKernel.RootResponseBounds1.sin_vertex_entry_bound
#print axioms KuramotoCore.QuarterKernel.RootResponseBounds1.sin_vertex_column_bound
#print axioms KuramotoCore.QuarterKernel.RootResponseBounds1.sin_vertex_row_bound
