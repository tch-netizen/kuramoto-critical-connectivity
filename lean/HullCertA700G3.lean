import HullPairs
import Hull700Coeffs

namespace KuramotoCore.Round12.Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 60000000

theorem safeA700G33 : Safe priceA700 true 3 3 := by
  have he := ef_implements priceA700 true 3 3
  have hc := target_continuous priceA700 true 3 3
  exact safe_of_box (Box.vert
    (Box.horiz
      (Box.radial (n:=1) (fx:=false) (fy:=false) (by decide) (by decide)
          (Radial.checked (a:=0) (b:=2) (c:=0) (d:=2) (m:=4) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^288) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=0) (b:=2) (c:=0) (d:=2) (m:=4) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^288) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
      (Box.vert
        (Box.horiz
          (Box.checked (a:=0) (b:=1) (c:=2) (d:=3) (m:=4) (B:=2^256) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=0) (b:=1) (c:=3) (d:=4) (m:=4) (B:=2^256) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.checked (a:=1) (b:=2) (c:=2) (d:=3) (m:=4) (B:=2^256) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=1) (b:=2) (c:=3) (d:=4) (m:=4) (B:=2^256) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
    (Box.horiz
      (Box.vert
        (Box.horiz
          (Box.checked (a:=2) (b:=3) (c:=0) (d:=1) (m:=4) (B:=2^256) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=2) (b:=3) (c:=1) (d:=2) (m:=4) (B:=2^256) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.checked (a:=3) (b:=4) (c:=0) (d:=1) (m:=4) (B:=2^256) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=3) (b:=4) (c:=1) (d:=2) (m:=4) (B:=2^256) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
      (Box.vert
        (Box.horiz
          (Box.checked (a:=2) (b:=3) (c:=2) (d:=3) (m:=4) (B:=2^256) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=2) (b:=3) (c:=3) (d:=4) (m:=4) (B:=2^256) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.checked (a:=3) (b:=4) (c:=2) (d:=3) (m:=4) (B:=2^256) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.radial (n:=1) (fx:=true) (fy:=true) (by decide) (by decide)
              (Radial.checked (a:=3) (b:=4) (c:=3) (d:=4) (m:=4) (fx:=true) (fy:=true) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^288) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
              (Radial.checked (a:=3) (b:=4) (c:=3) (d:=4) (m:=4) (fx:=true) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^288) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))))


end KuramotoCore.Round12.Hull

#print axioms KuramotoCore.Round12.Hull.safeA700G33
