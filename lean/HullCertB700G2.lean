import HullPairs
import Hull700Coeffs

namespace KuramotoCore.Round12.Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 60000000

theorem safeB700G22 : Safe priceB700 true 2 2 := by
  have he := ef_implements priceB700 true 2 2
  have hc := target_continuous priceB700 true 2 2
  exact safe_of_box (Box.vert
    (Box.horiz
      (Box.radial (n:=1) (fx:=false) (fy:=false) (by decide) (by decide)
          (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=2) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=2) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
      (Box.radial (n:=2) (fx:=false) (fy:=true) (by decide) (by decide)
          (Radial.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=2) (fx:=false) (fy:=true) (swap:=false) (l:=0) (h:=2) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.split (Radial.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=2) (fx:=false) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=2) (fx:=false) (fy:=true) (swap:=true) (l:=1) (h:=2) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))
    (Box.horiz
      (Box.radial (n:=2) (fx:=true) (fy:=false) (by decide) (by decide)
          (Radial.split (Radial.checked (a:=1) (b:=2) (c:=0) (d:=1) (m:=2) (fx:=true) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=1) (b:=2) (c:=0) (d:=1) (m:=2) (fx:=true) (fy:=false) (swap:=false) (l:=1) (h:=2) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
          (Radial.checked (a:=1) (b:=2) (c:=0) (d:=1) (m:=2) (fx:=true) (fy:=false) (swap:=true) (l:=0) (h:=2) (n:=2) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
      (Box.radial (n:=1) (fx:=true) (fy:=true) (by decide) (by decide)
          (Radial.checked (a:=1) (b:=2) (c:=1) (d:=2) (m:=2) (fx:=true) (fy:=true) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=1) (b:=2) (c:=1) (d:=2) (m:=2) (fx:=true) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))

theorem safeB700G23 : Safe priceB700 true 2 3 := by
  have he := ef_implements priceB700 true 2 3
  have hc := target_continuous priceB700 true 2 3
  exact safe_of_box (Box.vert
    (Box.horiz
      (Box.radial (n:=2) (fx:=false) (fy:=false) (by decide) (by decide)
          (Radial.checked (a:=0) (b:=8) (c:=0) (d:=8) (m:=16) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=2) (n:=2) (B:=2^416) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.split (Radial.checked (a:=0) (b:=8) (c:=0) (d:=8) (m:=16) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=2) (B:=2^416) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=0) (b:=8) (c:=0) (d:=8) (m:=16) (fx:=false) (fy:=false) (swap:=true) (l:=1) (h:=2) (n:=2) (B:=2^416) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
      (Box.vert
        (Box.horiz
          (Box.checked (a:=0) (b:=4) (c:=8) (d:=12) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=0) (b:=4) (c:=12) (d:=16) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.vert
                (Box.horiz
                  (Box.checked (a:=4) (b:=5) (c:=8) (d:=9) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=4) (b:=5) (c:=9) (d:=10) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                (Box.horiz
                  (Box.checked (a:=5) (b:=6) (c:=8) (d:=9) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=5) (b:=6) (c:=9) (d:=10) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
              (Box.checked (a:=4) (b:=6) (c:=10) (d:=12) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.horiz
              (Box.checked (a:=6) (b:=8) (c:=8) (d:=10) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=6) (b:=8) (c:=10) (d:=12) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.checked (a:=4) (b:=8) (c:=12) (d:=16) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
    (Box.horiz
      (Box.radial (n:=1) (fx:=true) (fy:=false) (by decide) (by decide)
          (Radial.checked (a:=8) (b:=16) (c:=0) (d:=8) (m:=16) (fx:=true) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=8) (b:=16) (c:=0) (d:=8) (m:=16) (fx:=true) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
      (Box.radial (n:=1) (fx:=true) (fy:=true) (by decide) (by decide)
          (Radial.checked (a:=8) (b:=16) (c:=8) (d:=16) (m:=16) (fx:=true) (fy:=true) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=8) (b:=16) (c:=8) (d:=16) (m:=16) (fx:=true) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))


end KuramotoCore.Round12.Hull

#print axioms KuramotoCore.Round12.Hull.safeB700G23
