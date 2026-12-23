import Seed3L13Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Sowing.Packed.Seed3
private theorem m13x768to780 : Region a12 a13 t13 768 780 := mkRegion (by decide +kernel)
private theorem m13x780to792 : Region a12 a13 t13 780 792 := mkRegion (by decide +kernel)
private theorem m13x768to792 : Region a12 a13 t13 768 792 := joinRegion m13x768to780 m13x780to792
private theorem m13x792to804 : Region a12 a13 t13 792 804 := mkRegion (by decide +kernel)
private theorem m13x804to816 : Region a12 a13 t13 804 816 := mkRegion (by decide +kernel)
private theorem m13x792to816 : Region a12 a13 t13 792 816 := joinRegion m13x792to804 m13x804to816
private theorem m13x768to816 : Region a12 a13 t13 768 816 := joinRegion m13x768to792 m13x792to816
private theorem m13x816to828 : Region a12 a13 t13 816 828 := mkRegion (by decide +kernel)
private theorem m13x828to840 : Region a12 a13 t13 828 840 := mkRegion (by decide +kernel)
private theorem m13x816to840 : Region a12 a13 t13 816 840 := joinRegion m13x816to828 m13x828to840
private theorem m13x840to852 : Region a12 a13 t13 840 852 := mkRegion (by decide +kernel)
private theorem m13x852to864 : Region a12 a13 t13 852 864 := mkRegion (by decide +kernel)
private theorem m13x840to864 : Region a12 a13 t13 840 864 := joinRegion m13x840to852 m13x852to864
private theorem m13x816to864 : Region a12 a13 t13 816 864 := joinRegion m13x816to840 m13x840to864
private theorem m13x768to864 : Region a12 a13 t13 768 864 := joinRegion m13x768to816 m13x816to864
private theorem m13x864to876 : Region a12 a13 t13 864 876 := mkRegion (by decide +kernel)
private theorem m13x876to888 : Region a12 a13 t13 876 888 := mkRegion (by decide +kernel)
private theorem m13x864to888 : Region a12 a13 t13 864 888 := joinRegion m13x864to876 m13x876to888
private theorem m13x888to900 : Region a12 a13 t13 888 900 := mkRegion (by decide +kernel)
private theorem m13x900to912 : Region a12 a13 t13 900 912 := mkRegion (by decide +kernel)
private theorem m13x888to912 : Region a12 a13 t13 888 912 := joinRegion m13x888to900 m13x900to912
private theorem m13x864to912 : Region a12 a13 t13 864 912 := joinRegion m13x864to888 m13x888to912
private theorem m13x912to924 : Region a12 a13 t13 912 924 := mkRegion (by decide +kernel)
private theorem m13x924to936 : Region a12 a13 t13 924 936 := mkRegion (by decide +kernel)
private theorem m13x912to936 : Region a12 a13 t13 912 936 := joinRegion m13x912to924 m13x924to936
private theorem m13x936to948 : Region a12 a13 t13 936 948 := mkRegion (by decide +kernel)
private theorem m13x948to960 : Region a12 a13 t13 948 960 := mkRegion (by decide +kernel)
private theorem m13x936to960 : Region a12 a13 t13 936 960 := joinRegion m13x936to948 m13x948to960
private theorem m13x912to960 : Region a12 a13 t13 912 960 := joinRegion m13x912to936 m13x936to960
private theorem m13x864to960 : Region a12 a13 t13 864 960 := joinRegion m13x864to912 m13x912to960
private theorem m13x768to960 : Region a12 a13 t13 768 960 := joinRegion m13x768to864 m13x864to960
theorem r13slice4 : Region a12 a13 t13 768 960 := m13x768to960
end Sowing.Packed.Seed3
