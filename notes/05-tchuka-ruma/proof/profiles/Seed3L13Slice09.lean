import Seed3L13Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Sowing.Packed.Seed3
private theorem m13x1728to1740 : Region a12 a13 t13 1728 1740 := mkRegion (by decide +kernel)
private theorem m13x1740to1752 : Region a12 a13 t13 1740 1752 := mkRegion (by decide +kernel)
private theorem m13x1728to1752 : Region a12 a13 t13 1728 1752 := joinRegion m13x1728to1740 m13x1740to1752
private theorem m13x1752to1764 : Region a12 a13 t13 1752 1764 := mkRegion (by decide +kernel)
private theorem m13x1764to1776 : Region a12 a13 t13 1764 1776 := mkRegion (by decide +kernel)
private theorem m13x1752to1776 : Region a12 a13 t13 1752 1776 := joinRegion m13x1752to1764 m13x1764to1776
private theorem m13x1728to1776 : Region a12 a13 t13 1728 1776 := joinRegion m13x1728to1752 m13x1752to1776
private theorem m13x1776to1788 : Region a12 a13 t13 1776 1788 := mkRegion (by decide +kernel)
private theorem m13x1788to1800 : Region a12 a13 t13 1788 1800 := mkRegion (by decide +kernel)
private theorem m13x1776to1800 : Region a12 a13 t13 1776 1800 := joinRegion m13x1776to1788 m13x1788to1800
private theorem m13x1800to1812 : Region a12 a13 t13 1800 1812 := mkRegion (by decide +kernel)
private theorem m13x1812to1824 : Region a12 a13 t13 1812 1824 := mkRegion (by decide +kernel)
private theorem m13x1800to1824 : Region a12 a13 t13 1800 1824 := joinRegion m13x1800to1812 m13x1812to1824
private theorem m13x1776to1824 : Region a12 a13 t13 1776 1824 := joinRegion m13x1776to1800 m13x1800to1824
private theorem m13x1728to1824 : Region a12 a13 t13 1728 1824 := joinRegion m13x1728to1776 m13x1776to1824
private theorem m13x1824to1836 : Region a12 a13 t13 1824 1836 := mkRegion (by decide +kernel)
private theorem m13x1836to1848 : Region a12 a13 t13 1836 1848 := mkRegion (by decide +kernel)
private theorem m13x1824to1848 : Region a12 a13 t13 1824 1848 := joinRegion m13x1824to1836 m13x1836to1848
private theorem m13x1848to1860 : Region a12 a13 t13 1848 1860 := mkRegion (by decide +kernel)
private theorem m13x1860to1872 : Region a12 a13 t13 1860 1872 := mkRegion (by decide +kernel)
private theorem m13x1848to1872 : Region a12 a13 t13 1848 1872 := joinRegion m13x1848to1860 m13x1860to1872
private theorem m13x1824to1872 : Region a12 a13 t13 1824 1872 := joinRegion m13x1824to1848 m13x1848to1872
private theorem m13x1872to1884 : Region a12 a13 t13 1872 1884 := mkRegion (by decide +kernel)
private theorem m13x1884to1896 : Region a12 a13 t13 1884 1896 := mkRegion (by decide +kernel)
private theorem m13x1872to1896 : Region a12 a13 t13 1872 1896 := joinRegion m13x1872to1884 m13x1884to1896
private theorem m13x1896to1908 : Region a12 a13 t13 1896 1908 := mkRegion (by decide +kernel)
private theorem m13x1908to1920 : Region a12 a13 t13 1908 1920 := mkRegion (by decide +kernel)
private theorem m13x1896to1920 : Region a12 a13 t13 1896 1920 := joinRegion m13x1896to1908 m13x1908to1920
private theorem m13x1872to1920 : Region a12 a13 t13 1872 1920 := joinRegion m13x1872to1896 m13x1896to1920
private theorem m13x1824to1920 : Region a12 a13 t13 1824 1920 := joinRegion m13x1824to1872 m13x1872to1920
private theorem m13x1728to1920 : Region a12 a13 t13 1728 1920 := joinRegion m13x1728to1824 m13x1824to1920
theorem r13slice9 : Region a12 a13 t13 1728 1920 := m13x1728to1920
end Sowing.Packed.Seed3
