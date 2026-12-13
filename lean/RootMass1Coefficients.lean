import RootMassData1
import RootMassPolynomial

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass1
open RootAlgebraicIntervals

set_option maxHeartbeats 4000000 in
theorem coefficientValues_eq (q : ℝ) (v u i : Fin 4) :
    coefficientValues q v u i=
      linearSlope (fun _ => 0) (beta q v) (gamma q v) (massCoefficients q v)
        (massVertices q u) (lowerVertices q u) (upperVertices q u) i+
          scales q v*massVertices q u i := by
  fin_cases v <;> fin_cases u <;> fin_cases i
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1951 q= -(e1704 q*((e34 q-e55 q)/2))+e1708 q*e63 q+
      (e1712 q*e55 q+(e1662 q*e63 q+(e2 q*e63 q+e1673 q*e63 q)))+e1716 q*e55 q
    dsimp only [e1,e2,e26,e389,e390,e1662,e1673,e1704,e1708,e1712,e1716,e1939,e1940,e1941,e1942,e1943,e1944,e1945,e1946,e1947,e1948,e1949,e1950,e1951]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2225 q= -(e1705 q*((e34 q-e63 q)/2))+e1709 q*e63 q+
      (e1664 q*e55 q+(e1713 q*e63 q+(e1665 q*e63 q+e2 q*e63 q)))+e1716 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e1664,e1665,e1705,e1709,e1713,e1716,e2213,e2214,e2215,e2216,e2217,e2218,e2219,e2220,e2221,e2222,e2223,e2224,e2225]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2459 q= -(e1706 q*((e34 q-e63 q)/2))+e1710 q*e63 q+
      (e2 q*e55 q+(e1667 q*e63 q+(e1714 q*e63 q+e1668 q*e63 q)))+e1716 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e1667,e1668,e1706,e1710,e1714,e1716,e2224,e2448,e2449,e2450,e2451,e2452,e2453,e2454,e2455,e2456,e2457,e2458,e2459]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2704 q= -(e1707 q*((e34 q-e63 q)/2))+e1711 q*e63 q+
      (e1671 q*e55 q+(e2 q*e63 q+(e1670 q*e63 q+e1715 q*e63 q)))+e1716 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e1670,e1671,e1707,e1711,e1715,e1716,e2224,e2693,e2694,e2695,e2696,e2697,e2698,e2699,e2700,e2701,e2702,e2703,e2704]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1973 q= -(e1704 q*((e34 q-e1661 q)/2))+e1708 q*e63 q+
      (e1712 q*e1661 q+(e1662 q*e1661 q+(e2 q*e63 q+e1673 q*e63 q)))+e1716 q*e1661 q
    dsimp only [e1,e2,e26,e1662,e1673,e1704,e1708,e1712,e1716,e1887,e1888,e1942,e1948,e1963,e1964,e1965,e1966,e1967,e1968,e1969,e1970,e1971,e1972,e1973]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2246 q= -(e1705 q*((e34 q-e1661 q)/2))+e1709 q*e63 q+
      (e1664 q*e1661 q+(e1713 q*e1661 q+(e1665 q*e63 q+e2 q*e63 q)))+e1716 q*e1661 q
    dsimp only [e1,e2,e26,e1664,e1665,e1705,e1709,e1713,e1716,e1887,e1888,e1972,e2216,e2222,e2237,e2238,e2239,e2240,e2241,e2242,e2243,e2244,e2245,e2246]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2476 q= -(e1706 q*((e34 q-e63 q)/2))+e1710 q*e63 q+
      (e2 q*e1661 q+(e1667 q*e1661 q+(e1714 q*e63 q+e1668 q*e63 q)))+e1716 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e1667,e1668,e1706,e1710,e1714,e1716,e2224,e2449,e2451,e2453,e2454,e2455,e2457,e2471,e2472,e2473,e2474,e2475,e2476]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2727 q= -(e1707 q*((e34 q-e63 q)/2))+e1711 q*e63 q+
      (e1671 q*e1661 q+(e2 q*e1661 q+(e1670 q*e63 q+e1715 q*e63 q)))+e1716 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e1670,e1671,e1707,e1711,e1715,e1716,e2224,e2694,e2696,e2698,e2699,e2700,e2702,e2722,e2723,e2724,e2725,e2726,e2727]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2009 q= -(e1704 q*((e34 q-e71 q)/2))+e1708 q*e75 q+
      (e1712 q*e71 q+(e1662 q*e71 q+(e2 q*e71 q+e1673 q*e75 q)))+e1716 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e1662,e1673,e1704,e1708,e1712,e1716,e1997,e1998,e1999,e2000,e2001,e2002,e2003,e2004,e2005,e2006,e2007,e2008,e2009]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2281 q= -(e1705 q*((e34 q-e71 q)/2))+e1709 q*e71 q+
      (e1664 q*e71 q+(e1713 q*e71 q+(e1665 q*e71 q+e2 q*e75 q)))+e1716 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e1664,e1665,e1705,e1709,e1713,e1716,e2008,e2270,e2271,e2272,e2273,e2274,e2275,e2276,e2277,e2278,e2279,e2280,e2281]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2510 q= -(e1706 q*((e34 q-e71 q)/2))+e1710 q*e75 q+
      (e2 q*e71 q+(e1667 q*e71 q+(e1714 q*e71 q+e1668 q*e75 q)))+e1716 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e1667,e1668,e1706,e1710,e1714,e1716,e2008,e2499,e2500,e2501,e2502,e2503,e2504,e2505,e2506,e2507,e2508,e2509,e2510]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2766 q= -(e1707 q*((e34 q-e75 q)/2))+e1711 q*e71 q+
      (e1671 q*e71 q+(e2 q*e71 q+(e1670 q*e71 q+e1715 q*e75 q)))+e1716 q*e75 q
    dsimp only [e1,e2,e26,e1396,e1397,e1670,e1671,e1707,e1711,e1715,e1716,e2754,e2755,e2756,e2757,e2758,e2759,e2760,e2761,e2762,e2763,e2764,e2765,e2766]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2038 q= -(e1704 q*((e34 q-e79 q)/2))+e1708 q*e79 q+
      (e1712 q*e79 q+(e1662 q*e79 q+(e2 q*e79 q+e1673 q*e79 q)))+e1716 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e1662,e1673,e1704,e1708,e1712,e1716,e2026,e2027,e2028,e2029,e2030,e2031,e2032,e2033,e2034,e2035,e2036,e2037,e2038]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2300 q= -(e1705 q*((e34 q-e79 q)/2))+e1709 q*e79 q+
      (e1664 q*e79 q+(e1713 q*e79 q+(e1665 q*e79 q+e2 q*e79 q)))+e1716 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e1664,e1665,e1705,e1709,e1713,e1716,e2037,e2289,e2290,e2291,e2292,e2293,e2294,e2295,e2296,e2297,e2298,e2299,e2300]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2538 q= -(e1706 q*((e34 q-e79 q)/2))+e1710 q*e79 q+
      (e2 q*e79 q+(e1667 q*e79 q+(e1714 q*e79 q+e1668 q*e79 q)))+e1716 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e1667,e1668,e1706,e1710,e1714,e1716,e2037,e2527,e2528,e2529,e2530,e2531,e2532,e2533,e2534,e2535,e2536,e2537,e2538]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2804 q= -(e1707 q*((e34 q-e79 q)/2))+e1711 q*e79 q+
      (e1671 q*e79 q+(e2 q*e79 q+(e1670 q*e79 q+e1715 q*e79 q)))+e1716 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e1670,e1671,e1707,e1711,e1715,e1716,e2037,e2793,e2794,e2795,e2796,e2797,e2798,e2799,e2800,e2801,e2802,e2803,e2804]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1986 q= -(e1760 q*((e34 q-e55 q)/2))+e1764 q*e63 q+
      (e1768 q*e55 q+(e1718 q*e63 q+(e2 q*e63 q+e1729 q*e63 q)))+e1772 q*e55 q
    dsimp only [e1,e2,e26,e389,e390,e1718,e1729,e1760,e1764,e1768,e1772,e1974,e1975,e1976,e1977,e1978,e1979,e1980,e1981,e1982,e1983,e1984,e1985,e1986]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2259 q= -(e1761 q*((e34 q-e63 q)/2))+e1765 q*e63 q+
      (e1720 q*e55 q+(e1769 q*e63 q+(e1721 q*e63 q+e2 q*e63 q)))+e1772 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e1720,e1721,e1761,e1765,e1769,e1772,e2247,e2248,e2249,e2250,e2251,e2252,e2253,e2254,e2255,e2256,e2257,e2258,e2259]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2488 q= -(e1762 q*((e34 q-e63 q)/2))+e1766 q*e63 q+
      (e2 q*e55 q+(e1723 q*e63 q+(e1770 q*e63 q+e1724 q*e63 q)))+e1772 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e1723,e1724,e1762,e1766,e1770,e1772,e2258,e2477,e2478,e2479,e2480,e2481,e2482,e2483,e2484,e2485,e2486,e2487,e2488]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2739 q= -(e1763 q*((e34 q-e63 q)/2))+e1767 q*e63 q+
      (e1727 q*e55 q+(e2 q*e63 q+(e1726 q*e63 q+e1771 q*e63 q)))+e1772 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e1726,e1727,e1763,e1767,e1771,e1772,e2258,e2728,e2729,e2730,e2731,e2732,e2733,e2734,e2735,e2736,e2737,e2738,e2739]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2072 q= -(e1760 q*((e34 q-e1661 q)/2))+e1764 q*e63 q+
      (e1768 q*e1661 q+(e1718 q*e1661 q+(e2 q*e63 q+e1729 q*e63 q)))+e1772 q*e1661 q
    dsimp only [e1,e2,e26,e1718,e1729,e1760,e1764,e1768,e1772,e1887,e1888,e1977,e1983,e2062,e2063,e2064,e2065,e2066,e2067,e2068,e2069,e2070,e2071,e2072]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2333 q= -(e1761 q*((e34 q-e1661 q)/2))+e1765 q*e63 q+
      (e1720 q*e1661 q+(e1769 q*e1661 q+(e1721 q*e63 q+e2 q*e63 q)))+e1772 q*e1661 q
    dsimp only [e1,e2,e26,e1720,e1721,e1761,e1765,e1769,e1772,e1887,e1888,e2071,e2250,e2256,e2324,e2325,e2326,e2327,e2328,e2329,e2330,e2331,e2332,e2333]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2566 q= -(e1762 q*((e34 q-e63 q)/2))+e1766 q*e63 q+
      (e2 q*e1661 q+(e1723 q*e1661 q+(e1770 q*e63 q+e1724 q*e63 q)))+e1772 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e1723,e1724,e1762,e1766,e1770,e1772,e2258,e2478,e2480,e2482,e2483,e2484,e2486,e2561,e2562,e2563,e2564,e2565,e2566]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2836 q= -(e1763 q*((e34 q-e63 q)/2))+e1767 q*e63 q+
      (e1727 q*e1661 q+(e2 q*e1661 q+(e1726 q*e63 q+e1771 q*e63 q)))+e1772 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e1726,e1727,e1763,e1767,e1771,e1772,e2258,e2729,e2731,e2733,e2734,e2735,e2737,e2831,e2832,e2833,e2834,e2835,e2836]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2094 q= -(e1760 q*((e34 q-e71 q)/2))+e1764 q*e75 q+
      (e1768 q*e71 q+(e1718 q*e71 q+(e2 q*e71 q+e1729 q*e75 q)))+e1772 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e1718,e1729,e1760,e1764,e1768,e1772,e2082,e2083,e2084,e2085,e2086,e2087,e2088,e2089,e2090,e2091,e2092,e2093,e2094]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2354 q= -(e1761 q*((e34 q-e71 q)/2))+e1765 q*e71 q+
      (e1720 q*e71 q+(e1769 q*e71 q+(e1721 q*e71 q+e2 q*e75 q)))+e1772 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e1720,e1721,e1761,e1765,e1769,e1772,e2093,e2343,e2344,e2345,e2346,e2347,e2348,e2349,e2350,e2351,e2352,e2353,e2354]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2587 q= -(e1762 q*((e34 q-e71 q)/2))+e1766 q*e75 q+
      (e2 q*e71 q+(e1723 q*e71 q+(e1770 q*e71 q+e1724 q*e75 q)))+e1772 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e1723,e1724,e1762,e1766,e1770,e1772,e2093,e2576,e2577,e2578,e2579,e2580,e2581,e2582,e2583,e2584,e2585,e2586,e2587]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2862 q= -(e1763 q*((e34 q-e75 q)/2))+e1767 q*e71 q+
      (e1727 q*e71 q+(e2 q*e71 q+(e1726 q*e71 q+e1771 q*e75 q)))+e1772 q*e75 q
    dsimp only [e1,e2,e26,e1396,e1397,e1726,e1727,e1763,e1767,e1771,e1772,e2850,e2851,e2852,e2853,e2854,e2855,e2856,e2857,e2858,e2859,e2860,e2861,e2862]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2125 q= -(e1760 q*((e34 q-e79 q)/2))+e1764 q*e79 q+
      (e1768 q*e79 q+(e1718 q*e79 q+(e2 q*e79 q+e1729 q*e79 q)))+e1772 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e1718,e1729,e1760,e1764,e1768,e1772,e2113,e2114,e2115,e2116,e2117,e2118,e2119,e2120,e2121,e2122,e2123,e2124,e2125]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2382 q= -(e1761 q*((e34 q-e79 q)/2))+e1765 q*e79 q+
      (e1720 q*e79 q+(e1769 q*e79 q+(e1721 q*e79 q+e2 q*e79 q)))+e1772 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e1720,e1721,e1761,e1765,e1769,e1772,e2124,e2371,e2372,e2373,e2374,e2375,e2376,e2377,e2378,e2379,e2380,e2381,e2382]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2612 q= -(e1762 q*((e34 q-e79 q)/2))+e1766 q*e79 q+
      (e2 q*e79 q+(e1723 q*e79 q+(e1770 q*e79 q+e1724 q*e79 q)))+e1772 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e1723,e1724,e1762,e1766,e1770,e1772,e2124,e2601,e2602,e2603,e2604,e2605,e2606,e2607,e2608,e2609,e2610,e2611,e2612]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2894 q= -(e1763 q*((e34 q-e79 q)/2))+e1767 q*e79 q+
      (e1727 q*e79 q+(e2 q*e79 q+(e1726 q*e79 q+e1771 q*e79 q)))+e1772 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e1726,e1727,e1763,e1767,e1771,e1772,e2124,e2883,e2884,e2885,e2886,e2887,e2888,e2889,e2890,e2891,e2892,e2893,e2894]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2018 q= -(e1820 q*((e34 q-e55 q)/2))+e1815 q*e63 q+
      (e326 q*e55 q+(e266 q*e63 q+(e2 q*e63 q+e1810 q*e63 q)))+e330 q*e55 q
    dsimp only [e1,e2,e26,e389,e390,e564,e565,e566,e575,e1810,e1815,e2010,e2011,e2012,e2013,e2014,e2015,e2016,e2017,e2018]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e855 q= -(e313 q*((e34 q-e63 q)/2))+e2 q*e63 q+
      (e268 q*e55 q+(e327 q*e63 q+(e276 q*e63 q+e2 q*e63 q)))+e330 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e845,e846,e847,e848,e849,e850,e851,e852,e853,e854,e855]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2519 q= -(e1823 q*((e34 q-e63 q)/2))+e1816 q*e63 q+
      (e2 q*e55 q+(e278 q*e63 q+(e328 q*e63 q+e1800 q*e63 q)))+e330 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e854,e1117,e1118,e1119,e1800,e1816,e2511,e2512,e2513,e2514,e2515,e2516,e2517,e2518,e2519]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2778 q= -(e1829 q*((e34 q-e63 q)/2))+e1817 q*e63 q+
      (e1809 q*e55 q+(e2 q*e63 q+(e1801 q*e63 q+e1830 q*e63 q)))+e330 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e854,e1801,e1809,e1817,e1829,e1830,e2767,e2768,e2769,e2770,e2771,e2772,e2773,e2774,e2775,e2776,e2777,e2778]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2105 q= -(e1820 q*((e34 q-e1661 q)/2))+e1815 q*e63 q+
      (e326 q*e1661 q+(e266 q*e1661 q+(e2 q*e63 q+e1810 q*e63 q)))+e330 q*e1661 q
    dsimp only [e1,e2,e26,e1810,e1815,e1887,e1888,e2010,e2016,e2095,e2096,e2097,e2098,e2099,e2100,e2101,e2102,e2103,e2104,e2105]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2363 q= -(e313 q*((e34 q-e1661 q)/2))+e2 q*e63 q+
      (e268 q*e1661 q+(e327 q*e1661 q+(e276 q*e63 q+e2 q*e63 q)))+e330 q*e1661 q
    dsimp only [e1,e2,e26,e848,e1887,e1888,e2104,e2355,e2356,e2357,e2358,e2359,e2360,e2361,e2362,e2363]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2593 q= -(e1823 q*((e34 q-e63 q)/2))+e1816 q*e63 q+
      (e2 q*e1661 q+(e278 q*e1661 q+(e328 q*e63 q+e1800 q*e63 q)))+e330 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e854,e1118,e1800,e1816,e2511,e2513,e2514,e2515,e2517,e2588,e2589,e2590,e2591,e2592,e2593]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2868 q= -(e1829 q*((e34 q-e63 q)/2))+e1817 q*e63 q+
      (e1809 q*e1661 q+(e2 q*e1661 q+(e1801 q*e63 q+e1830 q*e63 q)))+e330 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e854,e1801,e1809,e1817,e1829,e1830,e2768,e2770,e2772,e2773,e2774,e2776,e2863,e2864,e2865,e2866,e2867,e2868]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2155 q= -(e1820 q*((e34 q-e71 q)/2))+e1815 q*e75 q+
      (e326 q*e71 q+(e266 q*e71 q+(e2 q*e71 q+e1810 q*e75 q)))+e330 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e696,e697,e698,e707,e1810,e1815,e2147,e2148,e2149,e2150,e2151,e2152,e2153,e2154,e2155]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e991 q= -(e313 q*((e34 q-e71 q)/2))+e2 q*e71 q+
      (e268 q*e71 q+(e327 q*e71 q+(e276 q*e71 q+e2 q*e75 q)))+e330 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e707,e982,e983,e984,e985,e986,e987,e988,e989,e990,e991]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2637 q= -(e1823 q*((e34 q-e71 q)/2))+e1816 q*e75 q+
      (e2 q*e71 q+(e278 q*e71 q+(e328 q*e71 q+e1800 q*e75 q)))+e330 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e707,e1256,e1257,e1258,e1800,e1816,e2629,e2630,e2631,e2632,e2633,e2634,e2635,e2636,e2637]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2926 q= -(e1829 q*((e34 q-e75 q)/2))+e1817 q*e71 q+
      (e1809 q*e71 q+(e2 q*e71 q+(e1801 q*e71 q+e1830 q*e75 q)))+e330 q*e75 q
    dsimp only [e1,e2,e26,e1396,e1397,e1580,e1801,e1809,e1817,e1829,e1830,e2915,e2916,e2917,e2918,e2919,e2920,e2921,e2922,e2923,e2924,e2925,e2926]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2170 q= -(e1820 q*((e34 q-e79 q)/2))+e1815 q*e79 q+
      (e326 q*e79 q+(e266 q*e79 q+(e2 q*e79 q+e1810 q*e79 q)))+e330 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e715,e716,e717,e726,e1810,e1815,e2162,e2163,e2164,e2165,e2166,e2167,e2168,e2169,e2170]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e1007 q= -(e313 q*((e34 q-e79 q)/2))+e2 q*e79 q+
      (e268 q*e79 q+(e327 q*e79 q+(e276 q*e79 q+e2 q*e79 q)))+e330 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e726,e998,e999,e1000,e1001,e1002,e1003,e1004,e1005,e1006,e1007]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2652 q= -(e1823 q*((e34 q-e79 q)/2))+e1816 q*e79 q+
      (e2 q*e79 q+(e278 q*e79 q+(e328 q*e79 q+e1800 q*e79 q)))+e330 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e726,e1274,e1275,e1276,e1800,e1816,e2644,e2645,e2646,e2647,e2648,e2649,e2650,e2651,e2652]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2951 q= -(e1829 q*((e34 q-e79 q)/2))+e1817 q*e79 q+
      (e1809 q*e79 q+(e2 q*e79 q+(e1801 q*e79 q+e1830 q*e79 q)))+e330 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e726,e1801,e1809,e1817,e1829,e1830,e2940,e2941,e2942,e2943,e2944,e2945,e2946,e2947,e2948,e2949,e2950,e2951]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2051 q= -(e1873 q*((e34 q-e55 q)/2))+e1877 q*e63 q+
      (e1881 q*e55 q+(e1831 q*e63 q+(e2 q*e63 q+e1842 q*e63 q)))+e1885 q*e55 q
    dsimp only [e1,e2,e26,e389,e390,e1831,e1842,e1873,e1877,e1881,e1885,e2039,e2040,e2041,e2042,e2043,e2044,e2045,e2046,e2047,e2048,e2049,e2050,e2051]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2313 q= -(e1874 q*((e34 q-e63 q)/2))+e1878 q*e63 q+
      (e1833 q*e55 q+(e1882 q*e63 q+(e1834 q*e63 q+e2 q*e63 q)))+e1885 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e1833,e1834,e1874,e1878,e1882,e1885,e2301,e2302,e2303,e2304,e2305,e2306,e2307,e2308,e2309,e2310,e2311,e2312,e2313]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2550 q= -(e1875 q*((e34 q-e63 q)/2))+e1879 q*e63 q+
      (e2 q*e55 q+(e1836 q*e63 q+(e1883 q*e63 q+e1837 q*e63 q)))+e1885 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e1836,e1837,e1875,e1879,e1883,e1885,e2312,e2539,e2540,e2541,e2542,e2543,e2544,e2545,e2546,e2547,e2548,e2549,e2550]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2816 q= -(e1876 q*((e34 q-e63 q)/2))+e1880 q*e63 q+
      (e1840 q*e55 q+(e2 q*e63 q+(e1839 q*e63 q+e1884 q*e63 q)))+e1885 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e1839,e1840,e1876,e1880,e1884,e1885,e2312,e2805,e2806,e2807,e2808,e2809,e2810,e2811,e2812,e2813,e2814,e2815,e2816]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2136 q= -(e1873 q*((e34 q-e1661 q)/2))+e1877 q*e63 q+
      (e1881 q*e1661 q+(e1831 q*e1661 q+(e2 q*e63 q+e1842 q*e63 q)))+e1885 q*e1661 q
    dsimp only [e1,e2,e26,e1831,e1842,e1873,e1877,e1881,e1885,e1887,e1888,e2042,e2048,e2126,e2127,e2128,e2129,e2130,e2131,e2132,e2133,e2134,e2135,e2136]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2392 q= -(e1874 q*((e34 q-e1661 q)/2))+e1878 q*e63 q+
      (e1833 q*e1661 q+(e1882 q*e1661 q+(e1834 q*e63 q+e2 q*e63 q)))+e1885 q*e1661 q
    dsimp only [e1,e2,e26,e1833,e1834,e1874,e1878,e1882,e1885,e1887,e1888,e2135,e2304,e2310,e2383,e2384,e2385,e2386,e2387,e2388,e2389,e2390,e2391,e2392]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2618 q= -(e1875 q*((e34 q-e63 q)/2))+e1879 q*e63 q+
      (e2 q*e1661 q+(e1836 q*e1661 q+(e1883 q*e63 q+e1837 q*e63 q)))+e1885 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e1836,e1837,e1875,e1879,e1883,e1885,e2312,e2540,e2542,e2544,e2545,e2546,e2548,e2613,e2614,e2615,e2616,e2617,e2618]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2900 q= -(e1876 q*((e34 q-e63 q)/2))+e1880 q*e63 q+
      (e1840 q*e1661 q+(e2 q*e1661 q+(e1839 q*e63 q+e1884 q*e63 q)))+e1885 q*e63 q
    dsimp only [e1,e2,e26,e775,e776,e1839,e1840,e1876,e1880,e1884,e1885,e2312,e2806,e2808,e2810,e2811,e2812,e2814,e2895,e2896,e2897,e2898,e2899,e2900]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2183 q= -(e1873 q*((e34 q-e71 q)/2))+e1877 q*e75 q+
      (e1881 q*e71 q+(e1831 q*e71 q+(e2 q*e71 q+e1842 q*e75 q)))+e1885 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e1831,e1842,e1873,e1877,e1881,e1885,e2171,e2172,e2173,e2174,e2175,e2176,e2177,e2178,e2179,e2180,e2181,e2182,e2183]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2419 q= -(e1874 q*((e34 q-e71 q)/2))+e1878 q*e71 q+
      (e1833 q*e71 q+(e1882 q*e71 q+(e1834 q*e71 q+e2 q*e75 q)))+e1885 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e1833,e1834,e1874,e1878,e1882,e1885,e2182,e2408,e2409,e2410,e2411,e2412,e2413,e2414,e2415,e2416,e2417,e2418,e2419]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2664 q= -(e1875 q*((e34 q-e71 q)/2))+e1879 q*e75 q+
      (e2 q*e71 q+(e1836 q*e71 q+(e1883 q*e71 q+e1837 q*e75 q)))+e1885 q*e71 q
    dsimp only [e1,e2,e26,e392,e393,e1836,e1837,e1875,e1879,e1883,e1885,e2182,e2653,e2654,e2655,e2656,e2657,e2658,e2659,e2660,e2661,e2662,e2663,e2664]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2964 q= -(e1876 q*((e34 q-e75 q)/2))+e1880 q*e71 q+
      (e1840 q*e71 q+(e2 q*e71 q+(e1839 q*e71 q+e1884 q*e75 q)))+e1885 q*e75 q
    dsimp only [e1,e2,e26,e1396,e1397,e1839,e1840,e1876,e1880,e1884,e1885,e2952,e2953,e2954,e2955,e2956,e2957,e2958,e2959,e2960,e2961,e2962,e2963,e2964]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2203 q= -(e1873 q*((e34 q-e79 q)/2))+e1877 q*e79 q+
      (e1881 q*e79 q+(e1831 q*e79 q+(e2 q*e79 q+e1842 q*e79 q)))+e1885 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e1831,e1842,e1873,e1877,e1881,e1885,e2191,e2192,e2193,e2194,e2195,e2196,e2197,e2198,e2199,e2200,e2201,e2202,e2203]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2438 q= -(e1874 q*((e34 q-e79 q)/2))+e1878 q*e79 q+
      (e1833 q*e79 q+(e1882 q*e79 q+(e1834 q*e79 q+e2 q*e79 q)))+e1885 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e1833,e1834,e1874,e1878,e1882,e1885,e2202,e2427,e2428,e2429,e2430,e2431,e2432,e2433,e2434,e2435,e2436,e2437,e2438]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2683 q= -(e1875 q*((e34 q-e79 q)/2))+e1879 q*e79 q+
      (e2 q*e79 q+(e1836 q*e79 q+(e1883 q*e79 q+e1837 q*e79 q)))+e1885 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e1836,e1837,e1875,e1879,e1883,e1885,e2202,e2672,e2673,e2674,e2675,e2676,e2677,e2678,e2679,e2680,e2681,e2682,e2683]
    ring
  · simp only [linearSlope,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,zero_sub]
    change e2990 q= -(e1876 q*((e34 q-e79 q)/2))+e1880 q*e79 q+
      (e1840 q*e79 q+(e2 q*e79 q+(e1839 q*e79 q+e1884 q*e79 q)))+e1885 q*e79 q
    dsimp only [e1,e2,e26,e395,e396,e1839,e1840,e1876,e1880,e1884,e1885,e2202,e2979,e2980,e2981,e2982,e2983,e2984,e2985,e2986,e2987,e2988,e2989,e2990]
    ring

theorem profileCoefficients_eq (q : ℝ) (i : Fin 4) :
    profileCoefficients q i=matrixCoefficients (fun v u => coefficientValues q v u i) := by
  funext m
  fin_cases i <;> fin_cases m
  · rfl
  · change e1987 q=e1973 q+e1986 q
    dsimp only [e1,e2,e1987]
  · change e2019 q=e2009 q+e2018 q
    dsimp only [e1,e2,e2019]
  · change e2052 q=e2038 q+e2051 q
    dsimp only [e1,e2,e2052]
  · rfl
  · change e2106 q=e2094 q+e2105 q
    dsimp only [e1,e2,e2106]
  · change e2137 q=e2125 q+e2136 q
    dsimp only [e1,e2,e2137]
  · rfl
  · change e2184 q=e2170 q+e2183 q
    dsimp only [e1,e2,e2184]
  · rfl
  · rfl
  · change e2260 q=e2246 q+e2259 q
    dsimp only [e1,e2,e2260]
  · change e2282 q=e2281 q+e855 q
    dsimp only [e1,e2,e2282]
  · change e2314 q=e2300 q+e2313 q
    dsimp only [e1,e2,e2314]
  · rfl
  · change e2364 q=e2354 q+e2363 q
    dsimp only [e1,e2,e2364]
  · change e2393 q=e2382 q+e2392 q
    dsimp only [e1,e2,e2393]
  · rfl
  · change e2420 q=e1007 q+e2419 q
    dsimp only [e1,e2,e2420]
  · rfl
  · rfl
  · change e2489 q=e2476 q+e2488 q
    dsimp only [e1,e2,e2489]
  · change e2520 q=e2510 q+e2519 q
    dsimp only [e1,e2,e2520]
  · change e2551 q=e2538 q+e2550 q
    dsimp only [e1,e2,e2551]
  · rfl
  · change e2594 q=e2587 q+e2593 q
    dsimp only [e1,e2,e2594]
  · change e2619 q=e2612 q+e2618 q
    dsimp only [e1,e2,e2619]
  · rfl
  · change e2665 q=e2652 q+e2664 q
    dsimp only [e1,e2,e2665]
  · rfl
  · rfl
  · change e2740 q=e2727 q+e2739 q
    dsimp only [e1,e2,e2740]
  · change e2779 q=e2766 q+e2778 q
    dsimp only [e1,e2,e2779]
  · change e2817 q=e2804 q+e2816 q
    dsimp only [e1,e2,e2817]
  · rfl
  · change e2869 q=e2862 q+e2868 q
    dsimp only [e1,e2,e2869]
  · change e2901 q=e2894 q+e2900 q
    dsimp only [e1,e2,e2901]
  · rfl
  · change e2965 q=e2951 q+e2964 q
    dsimp only [e1,e2,e2965]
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
  · change e1897 q=(e55 q*e1661 q+e1661 q*e63 q)-(e55 q*((e34 q-e1661 q)/2)+e1661 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e1887,e1888,e1889,e1890,e1891,e1892,e1893,e1894,e1895,e1896,e1897]
    ring
  · change e413 q=(e55 q*e71 q+e71 q*e63 q)-(e55 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e392,e393,e394,e406,e407,e408,e409,e410,e411,e412,e413]
    ring
  · change e421 q=(e55 q*e79 q+e79 q*e63 q)-(e55 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e395,e396,e397,e414,e415,e416,e417,e418,e419,e420,e421]
    ring
  · change e1901 q=(e1661 q*e1661 q)-(e1661 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e1887,e1888,e1889,e1898,e1899,e1900,e1901]
    ring
  · change e1909 q=(e1661 q*e71 q+e71 q*e1661 q)-(e1661 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e1887,e1888,e1889,e1902,e1903,e1904,e1905,e1906,e1907,e1908,e1909]
    ring
  · change e1917 q=(e1661 q*e79 q+e79 q*e1661 q)-(e1661 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e395,e396,e397,e1887,e1888,e1889,e1910,e1911,e1912,e1913,e1914,e1915,e1916,e1917]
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
  · change e1919 q=(e63 q*e63 q+e1661 q*e63 q)-(e55 q*((e34 q-e1661 q)/2)+e1661 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e445,e1887,e1888,e1889,e1891,e1893,e1894,e1895,e1896,e1918,e1919]
    ring
  · change e453 q=(e63 q*e71 q+e71 q*e63 q)-(e55 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e392,e393,e394,e407,e409,e410,e411,e412,e451,e452,e453]
    ring
  · change e456 q=(e63 q*e79 q+e79 q*e63 q)-(e55 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e395,e396,e397,e415,e417,e418,e419,e420,e454,e455,e456]
    ring
  · change e1920 q=(e1661 q*e63 q)-(e1661 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e1887,e1888,e1889,e1891,e1899,e1900,e1920]
    ring
  · change e1922 q=(e1661 q*e71 q+e71 q*e63 q)-(e1661 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e407,e1887,e1888,e1889,e1902,e1905,e1906,e1907,e1908,e1921,e1922]
    ring
  · change e1924 q=(e1661 q*e79 q+e79 q*e63 q)-(e1661 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e395,e396,e397,e415,e1887,e1888,e1889,e1910,e1913,e1914,e1915,e1916,e1923,e1924]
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
  · change e1926 q=(e63 q*e63 q+e63 q*e63 q)-(e55 q*((e34 q-e1661 q)/2)+e1661 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e445,e1887,e1888,e1889,e1893,e1894,e1895,e1896,e1925,e1926]
    ring
  · change e472 q=(e63 q*e75 q+e71 q*e63 q)-(e55 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e392,e393,e394,e407,e409,e410,e411,e412,e470,e471,e472]
    ring
  · change e456 q=(e63 q*e79 q+e79 q*e63 q)-(e55 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e395,e396,e397,e415,e417,e418,e419,e420,e454,e455,e456]
    ring
  · change e1927 q=(e63 q*e63 q)-(e1661 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e445,e1887,e1888,e1889,e1899,e1900,e1927]
    ring
  · change e1928 q=(e63 q*e75 q+e71 q*e63 q)-(e1661 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e407,e470,e471,e1887,e1888,e1889,e1905,e1906,e1907,e1908,e1928]
    ring
  · change e1929 q=(e63 q*e79 q+e79 q*e63 q)-(e1661 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e395,e396,e397,e415,e454,e455,e1887,e1888,e1889,e1913,e1914,e1915,e1916,e1929]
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
  · change e1932 q=(e63 q*e1661 q+e63 q*e55 q)-(e55 q*((e34 q-e1661 q)/2)+e1661 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e447,e1887,e1888,e1889,e1893,e1894,e1895,e1896,e1930,e1931,e1932]
    ring
  · change e486 q=(e63 q*e71 q+e75 q*e55 q)-(e55 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e392,e393,e394,e409,e410,e411,e412,e451,e484,e485,e486]
    ring
  · change e488 q=(e63 q*e79 q+e79 q*e55 q)-(e55 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e55 q)/2))
    dsimp only [e1,e2,e26,e389,e390,e391,e395,e396,e397,e417,e418,e419,e420,e454,e464,e487,e488]
    ring
  · change e1933 q=(e63 q*e1661 q)-(e1661 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e1887,e1888,e1889,e1899,e1900,e1930,e1933]
    ring
  · change e1936 q=(e63 q*e71 q+e75 q*e1661 q)-(e1661 q*((e34 q-e71 q)/2)+e71 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e392,e393,e394,e451,e1887,e1888,e1889,e1905,e1906,e1907,e1908,e1934,e1935,e1936]
    ring
  · change e1938 q=(e63 q*e79 q+e79 q*e1661 q)-(e1661 q*((e34 q-e79 q)/2)+e79 q*((e34 q-e1661 q)/2))
    dsimp only [e1,e2,e26,e395,e396,e397,e454,e1887,e1888,e1889,e1911,e1913,e1914,e1915,e1916,e1937,e1938]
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

end KuramotoCore.QuarterKernel.RootMass1
#print axioms KuramotoCore.QuarterKernel.RootMass1.coefficientValues_eq
#print axioms KuramotoCore.QuarterKernel.RootMass1.profileCoefficients_eq
#print axioms KuramotoCore.QuarterKernel.RootMass1.flowCoefficients_eq
