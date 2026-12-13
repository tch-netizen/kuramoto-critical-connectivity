import HullPairs
import Hull700Coeffs

namespace KuramotoCore.Round12.Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 60000000

theorem safeB700P11 : Safe priceB700 false 1 1 := by
  have he := ef_implements priceB700 false 1 1
  have hc := target_continuous priceB700 false 1 1
  exact safe_of_box (Box.vert
    (Box.horiz
      (Box.radial (n:=1) (fx:=false) (fy:=false) (by decide) (by decide)
          (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=2) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=2) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
      (Box.radial (n:=1) (fx:=false) (fy:=true) (by decide) (by decide)
          (Radial.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=2) (fx:=false) (fy:=true) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=2) (fx:=false) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
    (Box.horiz
      (Box.radial (n:=1) (fx:=true) (fy:=false) (by decide) (by decide)
          (Radial.checked (a:=1) (b:=2) (c:=0) (d:=1) (m:=2) (fx:=true) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=1) (b:=2) (c:=0) (d:=1) (m:=2) (fx:=true) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
      (Box.radial (n:=1) (fx:=true) (fy:=true) (by decide) (by decide)
          (Radial.checked (a:=1) (b:=2) (c:=1) (d:=2) (m:=2) (fx:=true) (fy:=true) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=1) (b:=2) (c:=1) (d:=2) (m:=2) (fx:=true) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))

theorem safeB700P12 : Safe priceB700 false 1 2 := by
  have he := ef_implements priceB700 false 1 2
  have hc := target_continuous priceB700 false 1 2
  exact safe_of_box (Box.vert
    (Box.horiz
      (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=2) (B:=2^224) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.radial (n:=4) (fx:=false) (fy:=true) (by decide) (by decide)
          (Radial.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=2) (fx:=false) (fy:=true) (swap:=false) (l:=0) (h:=4) (n:=4) (B:=2^288) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.split (Radial.split (Radial.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=2) (fx:=false) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=4) (B:=2^288) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=2) (fx:=false) (fy:=true) (swap:=true) (l:=1) (h:=2) (n:=4) (B:=2^288) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
            (Radial.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=2) (fx:=false) (fy:=true) (swap:=true) (l:=2) (h:=4) (n:=4) (B:=2^288) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))
    (Box.horiz
      (Box.checked (a:=1) (b:=2) (c:=0) (d:=1) (m:=2) (B:=2^224) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.checked (a:=1) (b:=2) (c:=1) (d:=2) (m:=2) (B:=2^224) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))

theorem safeB700P13 : Safe priceB700 false 1 3 := by
  have he := ef_implements priceB700 false 1 3
  have hc := target_continuous priceB700 false 1 3
  exact safe_of_box (Box.vert
    (Box.horiz
      (Box.vert
        (Box.horiz
          (Box.radial (n:=4) (fx:=false) (fy:=false) (by decide) (by decide)
              (Radial.split (Radial.split (Radial.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=16) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=4) (B:=2^448) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                (Radial.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=16) (fx:=false) (fy:=false) (swap:=false) (l:=1) (h:=2) (n:=4) (B:=2^448) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
                (Radial.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=16) (fx:=false) (fy:=false) (swap:=false) (l:=2) (h:=4) (n:=4) (B:=2^448) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
              (Radial.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=16) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=4) (n:=4) (B:=2^448) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
          (Box.vert
            (Box.horiz
              (Box.vert
                (Box.horiz
                  (Box.checked (a:=0) (b:=1) (c:=4) (d:=5) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=0) (b:=1) (c:=5) (d:=6) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                (Box.horiz
                  (Box.checked (a:=1) (b:=2) (c:=4) (d:=5) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=1) (b:=2) (c:=5) (d:=6) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
              (Box.vert
                (Box.horiz
                  (Box.checked (a:=0) (b:=1) (c:=6) (d:=7) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=0) (b:=1) (c:=7) (d:=8) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                (Box.horiz
                  (Box.checked (a:=1) (b:=2) (c:=6) (d:=7) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=1) (b:=2) (c:=7) (d:=8) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
            (Box.horiz
              (Box.checked (a:=2) (b:=4) (c:=4) (d:=6) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=2) (b:=4) (c:=6) (d:=8) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.vert
                (Box.horiz
                  (Box.checked (a:=4) (b:=5) (c:=0) (d:=1) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=4) (b:=5) (c:=1) (d:=2) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                (Box.horiz
                  (Box.checked (a:=5) (b:=6) (c:=0) (d:=1) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=5) (b:=6) (c:=1) (d:=2) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
              (Box.checked (a:=4) (b:=6) (c:=2) (d:=4) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.horiz
              (Box.checked (a:=6) (b:=8) (c:=0) (d:=2) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=6) (b:=8) (c:=2) (d:=4) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.checked (a:=4) (b:=8) (c:=4) (d:=8) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
      (Box.vert
        (Box.horiz
          (Box.checked (a:=0) (b:=4) (c:=8) (d:=12) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.radial (n:=4) (fx:=false) (fy:=true) (by decide) (by decide)
              (Radial.checked (a:=0) (b:=4) (c:=12) (d:=16) (m:=16) (fx:=false) (fy:=true) (swap:=false) (l:=0) (h:=4) (n:=4) (B:=2^448) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
              (Radial.split (Radial.checked (a:=0) (b:=4) (c:=12) (d:=16) (m:=16) (fx:=false) (fy:=true) (swap:=true) (l:=0) (h:=2) (n:=4) (B:=2^448) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                (Radial.split (Radial.checked (a:=0) (b:=4) (c:=12) (d:=16) (m:=16) (fx:=false) (fy:=true) (swap:=true) (l:=2) (h:=3) (n:=4) (B:=2^448) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                (Radial.checked (a:=0) (b:=4) (c:=12) (d:=16) (m:=16) (fx:=false) (fy:=true) (swap:=true) (l:=3) (h:=4) (n:=4) (B:=2^448) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))))
        (Box.horiz
          (Box.checked (a:=4) (b:=8) (c:=8) (d:=12) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.horiz
              (Box.checked (a:=4) (b:=6) (c:=12) (d:=14) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=4) (b:=6) (c:=14) (d:=16) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.horiz
              (Box.checked (a:=6) (b:=8) (c:=12) (d:=14) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=6) (b:=8) (c:=14) (d:=16) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))
    (Box.horiz
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.checked (a:=8) (b:=10) (c:=0) (d:=2) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=8) (b:=10) (c:=2) (d:=4) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.horiz
              (Box.checked (a:=10) (b:=12) (c:=0) (d:=2) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=10) (b:=12) (c:=2) (d:=4) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.checked (a:=8) (b:=12) (c:=4) (d:=8) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.vert
                (Box.horiz
                  (Box.checked (a:=12) (b:=13) (c:=0) (d:=1) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=12) (b:=13) (c:=1) (d:=2) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                (Box.horiz
                  (Box.checked (a:=13) (b:=14) (c:=0) (d:=1) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=13) (b:=14) (c:=1) (d:=2) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
              (Box.checked (a:=12) (b:=14) (c:=2) (d:=4) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.horiz
              (Box.radial (n:=1) (fx:=true) (fy:=false) (by decide) (by decide)
                  (Radial.checked (a:=14) (b:=16) (c:=0) (d:=2) (m:=16) (fx:=true) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                  (Radial.checked (a:=14) (b:=16) (c:=0) (d:=2) (m:=16) (fx:=true) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
              (Box.checked (a:=14) (b:=16) (c:=2) (d:=4) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.checked (a:=12) (b:=16) (c:=4) (d:=8) (m:=16) (B:=2^352) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
      (Box.radial (n:=1) (fx:=true) (fy:=true) (by decide) (by decide)
          (Radial.checked (a:=8) (b:=16) (c:=8) (d:=16) (m:=16) (fx:=true) (fy:=true) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=8) (b:=16) (c:=8) (d:=16) (m:=16) (fx:=true) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))


end KuramotoCore.Round12.Hull

#print axioms KuramotoCore.Round12.Hull.safeB700P13
