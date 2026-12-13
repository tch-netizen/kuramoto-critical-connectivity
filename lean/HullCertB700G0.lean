import HullPairs
import Hull700Coeffs

namespace KuramotoCore.Round12.Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 60000000

theorem safeB700G00 : Safe priceB700 true 0 0 := by
  have he := ef_implements priceB700 true 0 0
  have hc := target_continuous priceB700 true 0 0
  exact safe_of_box (Box.vert
    (Box.horiz
      (Box.radial (n:=2) (fx:=false) (fy:=false) (by decide) (by decide)
          (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=2) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=2) (fx:=false) (fy:=false) (swap:=false) (l:=1) (h:=2) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
          (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=2) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=2) (fx:=false) (fy:=false) (swap:=true) (l:=1) (h:=2) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
      (Box.radial (n:=2) (fx:=false) (fy:=true) (by decide) (by decide)
          (Radial.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=2) (fx:=false) (fy:=true) (swap:=false) (l:=0) (h:=2) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.split (Radial.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=2) (fx:=false) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=2) (fx:=false) (fy:=true) (swap:=true) (l:=1) (h:=2) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))
    (Box.horiz
      (Box.radial (n:=2) (fx:=true) (fy:=false) (by decide) (by decide)
          (Radial.split (Radial.checked (a:=1) (b:=2) (c:=0) (d:=1) (m:=2) (fx:=true) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=1) (b:=2) (c:=0) (d:=1) (m:=2) (fx:=true) (fy:=false) (swap:=false) (l:=1) (h:=2) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
          (Radial.checked (a:=1) (b:=2) (c:=0) (d:=1) (m:=2) (fx:=true) (fy:=false) (swap:=true) (l:=0) (h:=2) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
      (Box.radial (n:=2) (fx:=true) (fy:=true) (by decide) (by decide)
          (Radial.split (Radial.checked (a:=1) (b:=2) (c:=1) (d:=2) (m:=2) (fx:=true) (fy:=true) (swap:=false) (l:=0) (h:=1) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=1) (b:=2) (c:=1) (d:=2) (m:=2) (fx:=true) (fy:=true) (swap:=false) (l:=1) (h:=2) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
          (Radial.split (Radial.checked (a:=1) (b:=2) (c:=1) (d:=2) (m:=2) (fx:=true) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=1) (b:=2) (c:=1) (d:=2) (m:=2) (fx:=true) (fy:=true) (swap:=true) (l:=1) (h:=2) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))))

theorem safeB700G01 : Safe priceB700 true 0 1 := by
  have he := ef_implements priceB700 true 0 1
  have hc := target_continuous priceB700 true 0 1
  exact safe_of_box (Box.vert
    (Box.horiz
      (Box.radial (n:=2) (fx:=false) (fy:=false) (by decide) (by decide)
          (Radial.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=8) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=2) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.split (Radial.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=8) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=8) (fx:=false) (fy:=false) (swap:=true) (l:=1) (h:=2) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
      (Box.checked (a:=0) (b:=4) (c:=4) (d:=8) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.horiz
      (Box.vert
        (Box.horiz
          (Box.checked (a:=4) (b:=6) (c:=0) (d:=2) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=4) (b:=6) (c:=2) (d:=4) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.checked (a:=6) (b:=7) (c:=0) (d:=1) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=6) (b:=7) (c:=1) (d:=2) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.horiz
              (Box.checked (a:=7) (b:=8) (c:=0) (d:=1) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=7) (b:=8) (c:=1) (d:=2) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.checked (a:=6) (b:=8) (c:=2) (d:=4) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
      (Box.radial (n:=1) (fx:=true) (fy:=true) (by decide) (by decide)
          (Radial.checked (a:=4) (b:=8) (c:=4) (d:=8) (m:=8) (fx:=true) (fy:=true) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=4) (b:=8) (c:=4) (d:=8) (m:=8) (fx:=true) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))

theorem safeB700G02 : Safe priceB700 true 0 2 := by
  have he := ef_implements priceB700 true 0 2
  have hc := target_continuous priceB700 true 0 2
  exact safe_of_box (Box.radial (n:=16) (fx:=false) (fy:=true) (by decide) (by decide)
      (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=true) (swap:=false) (l:=0) (h:=16) (n:=16) (B:=2^288) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
      (Radial.split (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=true) (swap:=true) (l:=0) (h:=4) (n:=16) (B:=2^288) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=true) (swap:=true) (l:=4) (h:=6) (n:=16) (B:=2^288) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=true) (swap:=true) (l:=6) (h:=8) (n:=16) (B:=2^288) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
        (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=true) (swap:=true) (l:=8) (h:=12) (n:=16) (B:=2^288) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=true) (swap:=true) (l:=12) (h:=14) (n:=16) (B:=2^288) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=true) (swap:=true) (l:=14) (h:=15) (n:=16) (B:=2^288) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=true) (swap:=true) (l:=15) (h:=16) (n:=16) (B:=2^288) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))))

theorem safeB700G03 : Safe priceB700 true 0 3 := by
  have he := ef_implements priceB700 true 0 3
  have hc := target_continuous priceB700 true 0 3
  exact safe_of_box (Box.vert
    (Box.horiz
      (Box.radial (n:=1) (fx:=false) (fy:=false) (by decide) (by decide)
          (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=2) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=2) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
      (Box.radial (n:=2) (fx:=false) (fy:=true) (by decide) (by decide)
          (Radial.split (Radial.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=2) (fx:=false) (fy:=true) (swap:=false) (l:=0) (h:=1) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=2) (fx:=false) (fy:=true) (swap:=false) (l:=1) (h:=2) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
          (Radial.split (Radial.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=2) (fx:=false) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=2) (fx:=false) (fy:=true) (swap:=true) (l:=1) (h:=2) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))
    (Box.horiz
      (Box.checked (a:=1) (b:=2) (c:=0) (d:=1) (m:=2) (B:=2^224) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.radial (n:=1) (fx:=true) (fy:=true) (by decide) (by decide)
          (Radial.checked (a:=1) (b:=2) (c:=1) (d:=2) (m:=2) (fx:=true) (fy:=true) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=1) (b:=2) (c:=1) (d:=2) (m:=2) (fx:=true) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))


end KuramotoCore.Round12.Hull

#print axioms KuramotoCore.Round12.Hull.safeB700G03
