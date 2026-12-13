import RayCell00Rows
import RayCell01Rows
import RayCell02Rows
import RayCell03Rows
import RayCell04Rows
import RayCell05Rows
import RayCell06Rows
import RayCell07Rows
import RayCell08Rows
import RayCell09Rows
import RayCell10Rows
import RayCell11Rows
import RayCell12Rows
import RayCell13Rows
import RayCell14Rows
import RayCell15Rows
import RayCell16Rows
import RayCell17Rows
import RayCell18Rows
import RayCell19Rows
import RayCell20Rows
import RayCell21Rows
import RayCell22Rows
import RayCell23Rows

namespace KuramotoCore.Round12.Rays
open SectorTrial

theorem covers_atlas (j : Fin 8) :
    CoversRange (SectorTrial.atlas j) (5/1000) (1/10) := by
  rw [show (1:ℝ)/10=100/1000 by norm_num]
  fin_cases j
  · exact (CoversRange.join (CoversRange.join (CoversRange.join Cell16.covers Cell15.covers) Cell14.covers) Cell13.covers)
  · exact (CoversRange.join (CoversRange.join Cell12.covers Cell11.covers) Cell10.covers)
  · exact (CoversRange.join (CoversRange.join (CoversRange.join Cell23.covers Cell22.covers) Cell21.covers) Cell20.covers)
  · exact (CoversRange.join (CoversRange.join Cell19.covers Cell18.covers) Cell17.covers)
  · exact (CoversRange.join (CoversRange.join Cell02.covers Cell01.covers) Cell00.covers)
  · exact (CoversRange.join (CoversRange.join Cell05.covers Cell04.covers) Cell03.covers)
  · exact (CoversRange.join Cell07.covers Cell06.covers)
  · exact (CoversRange.join Cell09.covers Cell08.covers)

end KuramotoCore.Round12.Rays

#print axioms KuramotoCore.Round12.Rays.covers_atlas
