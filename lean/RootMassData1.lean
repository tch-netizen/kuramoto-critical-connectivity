import RootAlgebraicIntervals
import QuarterMatrixPositive
import QuarterGlobalCertificate

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass1
open RootAlgebraicIntervals

noncomputable def massVertices (q : ℝ) : Fin 4→Fin 4→ℝ := ![![(e55 q),(e63 q),(e63 q),(e63 q)],![(e1661 q),(e1661 q),(e63 q),(e63 q)],![(e71 q),(e71 q),(e71 q),(e75 q)],![(e79 q),(e79 q),(e79 q),(e79 q)]]
noncomputable def upperVertices (q : ℝ) : Fin 4→Fin 4→ℝ := ![![(e63 q),(e63 q),(e63 q),(e63 q)],![(e63 q),(e63 q),(e63 q),(e63 q)],![(e75 q),(e71 q),(e75 q),(e71 q)],![(e79 q),(e79 q),(e79 q),(e79 q)]]
noncomputable def beta (q : ℝ) : Fin 4→Fin 4→ℝ := ![![(e1704 q),(e1705 q),(e1706 q),(e1707 q)],![(e1760 q),(e1761 q),(e1762 q),(e1763 q)],![(e1820 q),(e313 q),(e1823 q),(e1829 q)],![(e1873 q),(e1874 q),(e1875 q),(e1876 q)]]
noncomputable def gamma (q : ℝ) : Fin 4→Fin 4→ℝ := ![![(e1708 q),(e1709 q),(e1710 q),(e1711 q)],![(e1764 q),(e1765 q),(e1766 q),(e1767 q)],![(e1815 q),(e2 q),(e1816 q),(e1817 q)],![(e1877 q),(e1878 q),(e1879 q),(e1880 q)]]
noncomputable def cov (q : ℝ) : Fin 4→Fin 4→Fin 2→Fin 2→ℝ := ![![![![(e1662 q),(e1663 q)],![(e1663 q),(e1664 q)]],![![(e1665 q),(e1666 q)],![(e1666 q),(e1667 q)]],![![(e1668 q),(e1669 q)],![(e1669 q),(e1670 q)]],![![(e1671 q),(e1672 q)],![(e1672 q),(e1673 q)]]],![![![(e1718 q),(e1719 q)],![(e1719 q),(e1720 q)]],![![(e1721 q),(e1722 q)],![(e1722 q),(e1723 q)]],![![(e1724 q),(e1725 q)],![(e1725 q),(e1726 q)]],![![(e1727 q),(e1728 q)],![(e1728 q),(e1729 q)]]],![![![(e266 q),(e264 q)],![(e264 q),(e268 q)]],![![(e276 q),(e274 q)],![(e274 q),(e278 q)]],![![(e1800 q),(e1799 q)],![(e1799 q),(e1801 q)]],![![(e1809 q),(e1808 q)],![(e1808 q),(e1810 q)]]],![![![(e1831 q),(e1832 q)],![(e1832 q),(e1833 q)]],![![(e1834 q),(e1835 q)],![(e1835 q),(e1836 q)]],![![(e1837 q),(e1838 q)],![(e1838 q),(e1839 q)]],![![(e1840 q),(e1841 q)],![(e1841 q),(e1842 q)]]]]
noncomputable def cosMatrix (q : ℝ) : Fin 4→Fin 5→Fin 5→ℝ := ![![![(e1674 q),(e1675 q),(e1676 q),(e1677 q),(e1678 q)],![(e1675 q),(e1679 q),(e1680 q),(e1681 q),(e1682 q)],![(e1676 q),(e1680 q),(e1683 q),(e1684 q),(e1685 q)],![(e1677 q),(e1681 q),(e1684 q),(e1686 q),(e1687 q)],![(e1678 q),(e1682 q),(e1685 q),(e1687 q),(e1688 q)]],![![(e1730 q),(e1731 q),(e1732 q),(e1733 q),(e1734 q)],![(e1731 q),(e1735 q),(e1736 q),(e1737 q),(e1738 q)],![(e1732 q),(e1736 q),(e1739 q),(e1740 q),(e1741 q)],![(e1733 q),(e1737 q),(e1740 q),(e1742 q),(e1743 q)],![(e1734 q),(e1738 q),(e1741 q),(e1743 q),(e1744 q)]],![![(e208 q),(e226 q),(e227 q),(e226 q),(e1774 q)],![(e228 q),(e230 q),(e231 q),(e230 q),(e1786 q)],![(e232 q),(e234 q),(e235 q),(e234 q),(e1787 q)],![(e228 q),(e230 q),(e231 q),(e230 q),(e1786 q)],![(e1774 q),(e1788 q),(e1789 q),(e1788 q),(e1775 q)]],![![(e1843 q),(e1844 q),(e1845 q),(e1846 q),(e1847 q)],![(e1844 q),(e1848 q),(e1849 q),(e1850 q),(e1851 q)],![(e1845 q),(e1849 q),(e1852 q),(e1853 q),(e1854 q)],![(e1846 q),(e1850 q),(e1853 q),(e1855 q),(e1856 q)],![(e1847 q),(e1851 q),(e1854 q),(e1856 q),(e1857 q)]]]
noncomputable def sinMatrix (q : ℝ) : Fin 4→Fin 5→Fin 5→ℝ := ![![![(e1689 q),(e1690 q),(e1691 q),(e1692 q),(e1693 q)],![(e1690 q),(e1694 q),(e1695 q),(e1696 q),(e1697 q)],![(e1691 q),(e1695 q),(e1698 q),(e1699 q),(e1700 q)],![(e1692 q),(e1696 q),(e1699 q),(e1701 q),(e1702 q)],![(e1693 q),(e1697 q),(e1700 q),(e1702 q),(e1703 q)]],![![(e1745 q),(e1746 q),(e1747 q),(e1748 q),(e1749 q)],![(e1746 q),(e1750 q),(e1751 q),(e1752 q),(e1753 q)],![(e1747 q),(e1751 q),(e1754 q),(e1755 q),(e1756 q)],![(e1748 q),(e1752 q),(e1755 q),(e1757 q),(e1758 q)],![(e1749 q),(e1753 q),(e1756 q),(e1758 q),(e1759 q)]],![![(e219 q),(e238 q),(e239 q),(e240 q),(e1780 q)],![(e241 q),(e243 q),(e244 q),(e245 q),(e1790 q)],![(e246 q),(e248 q),(e249 q),(e250 q),(e1791 q)],![(e251 q),(e253 q),(e254 q),(e255 q),(e1792 q)],![(e1780 q),(e1793 q),(e1794 q),(e1795 q),(e1781 q)]],![![(e1858 q),(e1859 q),(e1860 q),(e1861 q),(e1862 q)],![(e1859 q),(e1863 q),(e1864 q),(e1865 q),(e1866 q)],![(e1860 q),(e1864 q),(e1867 q),(e1868 q),(e1869 q)],![(e1861 q),(e1865 q),(e1868 q),(e1870 q),(e1871 q)],![(e1862 q),(e1866 q),(e1869 q),(e1871 q),(e1872 q)]]]
noncomputable def massCoefficients (q : ℝ) : Fin 4→Fin 4→Fin 4→ℝ := ![![![(e1712 q),(e1662 q),(e2 q),(e1673 q)],![(e1664 q),(e1713 q),(e1665 q),(e2 q)],![(e2 q),(e1667 q),(e1714 q),(e1668 q)],![(e1671 q),(e2 q),(e1670 q),(e1715 q)]],![![(e1768 q),(e1718 q),(e2 q),(e1729 q)],![(e1720 q),(e1769 q),(e1721 q),(e2 q)],![(e2 q),(e1723 q),(e1770 q),(e1724 q)],![(e1727 q),(e2 q),(e1726 q),(e1771 q)]],![![(e326 q),(e266 q),(e2 q),(e1810 q)],![(e268 q),(e327 q),(e276 q),(e2 q)],![(e2 q),(e278 q),(e328 q),(e1800 q)],![(e1809 q),(e2 q),(e1801 q),(e1830 q)]],![![(e1881 q),(e1831 q),(e2 q),(e1842 q)],![(e1833 q),(e1882 q),(e1834 q),(e2 q)],![(e2 q),(e1836 q),(e1883 q),(e1837 q)],![(e1840 q),(e2 q),(e1839 q),(e1884 q)]]]
noncomputable def scales (q : ℝ) : Fin 4→ℝ := ![(e1716 q),(e1772 q),(e330 q),(e1885 q)]
noncomputable def coefficientValues (q : ℝ) : Fin 4→Fin 4→Fin 4→ℝ := ![![![(e1951 q),(e2225 q),(e2459 q),(e2704 q)],![(e1973 q),(e2246 q),(e2476 q),(e2727 q)],![(e2009 q),(e2281 q),(e2510 q),(e2766 q)],![(e2038 q),(e2300 q),(e2538 q),(e2804 q)]],![![(e1986 q),(e2259 q),(e2488 q),(e2739 q)],![(e2072 q),(e2333 q),(e2566 q),(e2836 q)],![(e2094 q),(e2354 q),(e2587 q),(e2862 q)],![(e2125 q),(e2382 q),(e2612 q),(e2894 q)]],![![(e2018 q),(e855 q),(e2519 q),(e2778 q)],![(e2105 q),(e2363 q),(e2593 q),(e2868 q)],![(e2155 q),(e991 q),(e2637 q),(e2926 q)],![(e2170 q),(e1007 q),(e2652 q),(e2951 q)]],![![(e2051 q),(e2313 q),(e2550 q),(e2816 q)],![(e2136 q),(e2392 q),(e2618 q),(e2900 q)],![(e2183 q),(e2419 q),(e2664 q),(e2964 q)],![(e2203 q),(e2438 q),(e2683 q),(e2990 q)]]]
noncomputable def profileCoefficients (q : ℝ) : Fin 4→Fin 10→ℝ := ![![(e1951 q),(e1987 q),(e2019 q),(e2052 q),(e2072 q),(e2106 q),(e2137 q),(e2155 q),(e2184 q),(e2203 q)],![(e2225 q),(e2260 q),(e2282 q),(e2314 q),(e2333 q),(e2364 q),(e2393 q),(e991 q),(e2420 q),(e2438 q)],![(e2459 q),(e2489 q),(e2520 q),(e2551 q),(e2566 q),(e2594 q),(e2619 q),(e2637 q),(e2665 q),(e2683 q)],![(e2704 q),(e2740 q),(e2779 q),(e2817 q),(e2836 q),(e2869 q),(e2901 q),(e2926 q),(e2965 q),(e2990 q)]]
noncomputable def flowCoefficients (q : ℝ) : Fin 4→Fin 10→ℝ := ![![(e400 q),(e1897 q),(e413 q),(e421 q),(e1901 q),(e1909 q),(e1917 q),(e432 q),(e440 q),(e444 q)],![(e446 q),(e1919 q),(e453 q),(e456 q),(e1920 q),(e1922 q),(e1924 q),(e432 q),(e440 q),(e444 q)],![(e446 q),(e1926 q),(e472 q),(e456 q),(e1927 q),(e1928 q),(e1929 q),(e477 q),(e480 q),(e444 q)],![(e481 q),(e1932 q),(e486 q),(e488 q),(e1933 q),(e1936 q),(e1938 q),(e492 q),(e495 q),(e444 q)]]
noncomputable def responseBasis (q : ℝ) : Fin 2→Fin 5→Fin 2→ℝ := ![![![(e1 q),(e2 q)],![(e205 q),(e2 q)],![(e207 q),(e2 q)],![(e205 q),(e2 q)],![(e2 q),(e1 q)]],![![(e1 q),(e2 q)],![(e215 q),(e2 q)],![(e217 q),(e2 q)],![(e218 q),(e2 q)],![(e2 q),(e1 q)]]]
noncomputable def responseParameters (q : ℝ) : Fin 2→Fin 2→Fin 2→ℝ := ![![![(e208 q),(e1774 q)],![(e1774 q),(e1775 q)]],![![(e219 q),(e1780 q)],![(e1780 q),(e1781 q)]]]
noncomputable def remainderPositive (q : ℝ) : Fin 4→Fin 4→Fin 4→ℝ := ![![![(e1962 q),(e1996 q),(e2025 q),(e2061 q)],![0,(e2081 q),(e2112 q),(e2146 q)],![0,0,(e2 q),(e2190 q)],![0,0,0,(e2212 q)]],![![(e2236 q),(e2269 q),(e2288 q),(e2323 q)],![0,(e2342 q),(e2370 q),(e2402 q)],![0,0,(e2 q),(e2426 q)],![0,0,0,(e2447 q)]],![![(e2470 q),(e2498 q),(e2526 q),(e2560 q)],![0,(e2575 q),(e2600 q),(e2628 q)],![0,0,(e2 q),(e2671 q)],![0,0,0,(e2692 q)]],![![(e2721 q),(e2753 q),(e2792 q),(e2830 q)],![0,(e2849 q),(e2882 q),(e2914 q)],![0,0,(e2939 q),(e2978 q)],![0,0,0,(e3003 q)]]]
noncomputable def eta : Fin 4→Fin 4→ℝ := ![![0,0,(77567711/5000000),(3/2500000)],![0,0,(1338341/1250000),(11/5000000)],![0,0,(239/10000000),(167/10000000)],![(1/312500),(111/10000000),(13/1000000),(33/10000000)]]
noncomputable def remainderGram : Fin 4→Fin 4→Fin 4→ℝ := ![![![0,(717/10000000),(507/2500000),(-1/625000)],![0,0,0,(371939/10000000)],![0,0,0,0],![0,(1123/10000000),(-81/625000),(73/10000000)]],![![0,(-3/10000000),(-637/2000000),(-19739/5000000)],![0,(1571/10000000),(1/1000000),(-1251/1000000)],![0,0,0,0],![0,(1/156250),(-409/10000000),(153563/5000000)]],![![0,(-19/2500000),(-1/10000000),(3521139/10000000)],![0,(-1/2500000),(-14837/10000000),(-47/1250000)],![0,0,0,0],![0,(-3867/10000000),(3/2000000),(-69023/10000000)]],![![(111/2000000),(-1659/5000000),(-154861/10000000),(-20987/5000000)],![0,0,(26577/1000000),(-927893/5000000)],![(3/1000000),(-1/25000),(53577/400000),(363261/10000000)],![(1961/10000000),(189/2000000),(23639/10000000),(321/500000)]]]
noncomputable def lowerVertices (q : ℝ) (v i : Fin 4) : ℝ := (e34 q-massVertices q v i)/2

theorem massCoefficients_eq (q : ℝ) (v : Fin 4) :
    massCoefficients q v=matrixH (cov q v) (cosMatrix q v) (sinMatrix q v) := by
  funext i j
  fin_cases v <;> fin_cases i <;> fin_cases j
  · change e1712 q=e1679 q+e1694 q
    norm_num only [e1712,e1679,e1694]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e1713 q=e1683 q+e1698 q
    norm_num only [e1713,e1683,e1698]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e1714 q=e1686 q+e1701 q
    norm_num only [e1714,e1686,e1701]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e1715 q=e1688 q+e1703 q
    norm_num only [e1715,e1688,e1703]
  · change e1768 q=e1735 q+e1750 q
    norm_num only [e1768,e1735,e1750]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e1769 q=e1739 q+e1754 q
    norm_num only [e1769,e1739,e1754]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e1770 q=e1742 q+e1757 q
    norm_num only [e1770,e1742,e1757]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e1771 q=e1744 q+e1759 q
    norm_num only [e1771,e1744,e1759]
  · change e326 q=e230 q+e243 q
    norm_num only [e326,e230,e243]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e327 q=e235 q+e249 q
    norm_num only [e327,e235,e249]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e328 q=e230 q+e255 q
    norm_num only [e328,e230,e255]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e1830 q=e1775 q+e1781 q
    norm_num only [e1830,e1775,e1781]
  · change e1881 q=e1848 q+e1863 q
    norm_num only [e1881,e1848,e1863]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e1882 q=e1852 q+e1867 q
    norm_num only [e1882,e1852,e1867]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e1883 q=e1855 q+e1870 q
    norm_num only [e1883,e1855,e1870]
  · rfl
  · rfl
  · rfl
  · rfl
  · change e1884 q=e1857 q+e1872 q
    norm_num only [e1884,e1857,e1872]

theorem scales_eq (q : ℝ) (v : Fin 4) :
    scales q v=cosMatrix q v 0 0+sinMatrix q v 0 0 := by
  fin_cases v <;> norm_num [scales,cosMatrix,sinMatrix,
    e330,e1716,e1772,e1885,e1674,e1675,e1676,e1677,e1678,e1679,e1680,e1681,e1682,e1683,e1684,e1685,e1686,e1687,e1688,e1689,e1690,e1691,e1692,e1693,e1694,e1695,e1696,e1697,e1698,e1699,e1700,e1701,e1702,e1703,e1730,e1731,e1732,e1733,e1734,e1735,e1736,e1737,e1738,e1739,e1740,e1741,e1742,e1743,e1744,e1745,e1746,e1747,e1748,e1749,e1750,e1751,e1752,e1753,e1754,e1755,e1756,e1757,e1758,e1759,e1774,e1775,e1780,e1781,e1843,e1844,e1845,e1846,e1847,e1848,e1849,e1850,e1851,e1852,e1853,e1854,e1855,e1856,e1857,e1858,e1859,e1860,e1861,e1862,e1863,e1864,e1865,e1866,e1867,e1868,e1869,e1870,e1871,e1872]

theorem gamma_nonneg (q : ℝ) (v i : Fin 4) : 0≤gamma q v i := by
  fin_cases v <;> fin_cases i <;> norm_num [gamma,e2,e1708,e1709,e1710,e1711,e1764,e1765,e1766,e1767,e1815,e1816,e1817,e1877,e1878,e1879,e1880]

theorem eta_nonneg (i e : Fin 4) : 0≤eta i e := by
  fin_cases i <;> fin_cases e <;> norm_num [eta]

theorem beta_nonneg (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v i : Fin 4) :
    0≤beta q v i := by
  fin_cases v <;> fin_cases i
  · norm_num [beta,e1704]
  · norm_num [beta,e1705]
  · norm_num [beta,e1706]
  · norm_num [beta,e1707]
  · norm_num [beta,e1760]
  · norm_num [beta,e1761]
  · norm_num [beta,e1762]
  · norm_num [beta,e1763]
  · exact (s1_critical_beta0 q hq).le
  · exact (s1_critical_beta1 q hq).le
  · exact (s1_critical_beta2 q hq).le
  · exact (s1_critical_beta3 q).le
  · norm_num [beta,e1873]
  · norm_num [beta,e1874]
  · norm_num [beta,e1875]
  · norm_num [beta,e1876]

theorem scales_lower (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (v : Fin 4) :
    (1/2:ℝ)≤scales q v := by
  fin_cases v
  · norm_num [scales,e1716]
  · norm_num [scales,e1772]
  · have h := s1_v2_scale_half q hq
    change (1/2:ℝ)≤e330 q
    dsimp only [e331,e135] at h
    linarith only [h]
  · norm_num [scales,e1885]

theorem remainder_nonneg (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (i v w : Fin 4) :
    0≤remainderPositive q i v w := by
  fin_cases i <;> fin_cases v <;> fin_cases w
  · exact (s1_N0_0_0 q hq).le
  · exact (s1_N0_0_1 q hq).le
  · exact (s1_N0_0_2 q hq).le
  · exact (s1_N0_0_3 q hq).le
  · norm_num [remainderPositive]
  · exact (s1_N0_1_1 q hq).le
  · exact (s1_N0_1_2 q hq).le
  · exact (s1_N0_1_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive,e2]
  · exact (s1_N0_2_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · exact (s1_N0_3_3 q hq).le
  · exact (s1_N1_0_0 q hq).le
  · exact (s1_N1_0_1 q hq).le
  · exact (s1_N1_0_2 q hq).le
  · exact (s1_N1_0_3 q hq).le
  · norm_num [remainderPositive]
  · exact (s1_N1_1_1 q hq).le
  · exact (s1_N1_1_2 q hq).le
  · exact (s1_N1_1_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive,e2]
  · exact (s1_N1_2_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · exact (s1_N1_3_3 q hq).le
  · exact (s1_N2_0_0 q hq).le
  · exact (s1_N2_0_1 q hq).le
  · exact (s1_N2_0_2 q hq).le
  · exact (s1_N2_0_3 q hq).le
  · norm_num [remainderPositive]
  · exact (s1_N2_1_1 q hq).le
  · exact (s1_N2_1_2 q hq).le
  · exact (s1_N2_1_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive,e2]
  · exact (s1_N2_2_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · exact (s1_N2_3_3 q hq).le
  · exact (s1_N3_0_0 q hq).le
  · exact (s1_N3_0_1 q hq).le
  · exact (s1_N3_0_2 q hq).le
  · exact (s1_N3_0_3 q hq).le
  · norm_num [remainderPositive]
  · exact (s1_N3_1_1 q hq).le
  · exact (s1_N3_1_2 q hq).le
  · exact (s1_N3_1_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · exact (s1_N3_2_2 q hq).le
  · exact (s1_N3_2_3 q hq).le
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · norm_num [remainderPositive]
  · exact (s1_N3_3_3 q hq).le

end KuramotoCore.QuarterKernel.RootMass1

#print axioms KuramotoCore.QuarterKernel.RootMass1.massCoefficients_eq
#print axioms KuramotoCore.QuarterKernel.RootMass1.scales_eq
#print axioms KuramotoCore.QuarterKernel.RootMass1.gamma_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass1.eta_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass1.beta_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass1.scales_lower
#print axioms KuramotoCore.QuarterKernel.RootMass1.remainder_nonneg
