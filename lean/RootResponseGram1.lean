import RootMass1Vertex0
import RootMass1Vertex1
import RootMass1Vertex3
import RootMass1Response

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootResponseGram1
open RootMass1 RootAlgebraicIntervals

set_option maxHeartbeats 3000000 in
theorem cos_gram_0 (q : ℝ) :
    cosMatrix q 0=gramMatrix Vertex0.cosGram := by
  change ![![(e1674 q),(e1675 q),(e1676 q),(e1677 q),(e1678 q)],![(e1675 q),(e1679 q),(e1680 q),(e1681 q),(e1682 q)],![(e1676 q),(e1680 q),(e1683 q),(e1684 q),(e1685 q)],![(e1677 q),(e1681 q),(e1684 q),(e1686 q),(e1687 q)],![(e1678 q),(e1682 q),(e1685 q),(e1687 q),(e1688 q)]]=gramMatrix Vertex0.cosGram
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cosMatrix,gramMatrix,Vertex0.cosGram,e1674,e1675,e1676,e1677,e1678,e1679,e1680,e1681,e1682,e1683,e1684,e1685,e1686,e1687,e1688,Fin.sum_univ_succ]

set_option maxHeartbeats 3000000 in
theorem cos_gram_1 (q : ℝ) :
    cosMatrix q 1=gramMatrix Vertex1.cosGram := by
  change ![![(e1730 q),(e1731 q),(e1732 q),(e1733 q),(e1734 q)],![(e1731 q),(e1735 q),(e1736 q),(e1737 q),(e1738 q)],![(e1732 q),(e1736 q),(e1739 q),(e1740 q),(e1741 q)],![(e1733 q),(e1737 q),(e1740 q),(e1742 q),(e1743 q)],![(e1734 q),(e1738 q),(e1741 q),(e1743 q),(e1744 q)]]=gramMatrix Vertex1.cosGram
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cosMatrix,gramMatrix,Vertex1.cosGram,e1730,e1731,e1732,e1733,e1734,e1735,e1736,e1737,e1738,e1739,e1740,e1741,e1742,e1743,e1744,Fin.sum_univ_succ]

set_option maxHeartbeats 3000000 in
theorem cos_gram_3 (q : ℝ) :
    cosMatrix q 3=gramMatrix Vertex3.cosGram := by
  change ![![(e1843 q),(e1844 q),(e1845 q),(e1846 q),(e1847 q)],![(e1844 q),(e1848 q),(e1849 q),(e1850 q),(e1851 q)],![(e1845 q),(e1849 q),(e1852 q),(e1853 q),(e1854 q)],![(e1846 q),(e1850 q),(e1853 q),(e1855 q),(e1856 q)],![(e1847 q),(e1851 q),(e1854 q),(e1856 q),(e1857 q)]]=gramMatrix Vertex3.cosGram
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cosMatrix,gramMatrix,Vertex3.cosGram,e1843,e1844,e1845,e1846,e1847,e1848,e1849,e1850,e1851,e1852,e1853,e1854,e1855,e1856,e1857,Fin.sum_univ_succ]

set_option maxHeartbeats 3000000 in
theorem sin_gram_0 (q : ℝ) :
    sinMatrix q 0=gramMatrix Vertex0.sinGram := by
  change ![![(e1689 q),(e1690 q),(e1691 q),(e1692 q),(e1693 q)],![(e1690 q),(e1694 q),(e1695 q),(e1696 q),(e1697 q)],![(e1691 q),(e1695 q),(e1698 q),(e1699 q),(e1700 q)],![(e1692 q),(e1696 q),(e1699 q),(e1701 q),(e1702 q)],![(e1693 q),(e1697 q),(e1700 q),(e1702 q),(e1703 q)]]=gramMatrix Vertex0.sinGram
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sinMatrix,gramMatrix,Vertex0.sinGram,e1689,e1690,e1691,e1692,e1693,e1694,e1695,e1696,e1697,e1698,e1699,e1700,e1701,e1702,e1703,Fin.sum_univ_succ]

set_option maxHeartbeats 3000000 in
theorem sin_gram_1 (q : ℝ) :
    sinMatrix q 1=gramMatrix Vertex1.sinGram := by
  change ![![(e1745 q),(e1746 q),(e1747 q),(e1748 q),(e1749 q)],![(e1746 q),(e1750 q),(e1751 q),(e1752 q),(e1753 q)],![(e1747 q),(e1751 q),(e1754 q),(e1755 q),(e1756 q)],![(e1748 q),(e1752 q),(e1755 q),(e1757 q),(e1758 q)],![(e1749 q),(e1753 q),(e1756 q),(e1758 q),(e1759 q)]]=gramMatrix Vertex1.sinGram
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sinMatrix,gramMatrix,Vertex1.sinGram,e1745,e1746,e1747,e1748,e1749,e1750,e1751,e1752,e1753,e1754,e1755,e1756,e1757,e1758,e1759,Fin.sum_univ_succ]

set_option maxHeartbeats 3000000 in
theorem sin_gram_3 (q : ℝ) :
    sinMatrix q 3=gramMatrix Vertex3.sinGram := by
  change ![![(e1858 q),(e1859 q),(e1860 q),(e1861 q),(e1862 q)],![(e1859 q),(e1863 q),(e1864 q),(e1865 q),(e1866 q)],![(e1860 q),(e1864 q),(e1867 q),(e1868 q),(e1869 q)],![(e1861 q),(e1865 q),(e1868 q),(e1870 q),(e1871 q)],![(e1862 q),(e1866 q),(e1869 q),(e1871 q),(e1872 q)]]=gramMatrix Vertex3.sinGram
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sinMatrix,gramMatrix,Vertex3.sinGram,e1858,e1859,e1860,e1861,e1862,e1863,e1864,e1865,e1866,e1867,e1868,e1869,e1870,e1871,e1872,Fin.sum_univ_succ]

end KuramotoCore.QuarterKernel.RootResponseGram1
#print axioms KuramotoCore.QuarterKernel.RootResponseGram1.cos_gram_0
#print axioms KuramotoCore.QuarterKernel.RootResponseGram1.sin_gram_3
