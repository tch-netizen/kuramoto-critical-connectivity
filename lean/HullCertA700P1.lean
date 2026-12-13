import HullPairs
import Hull700Coeffs

namespace KuramotoCore.Round12.Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 60000000

theorem safeA700P11 : Safe priceA700 false 1 1 := by
  have he := ef_implements priceA700 false 1 1
  have hc := target_continuous priceA700 false 1 1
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

theorem safeA700P12 : Safe priceA700 false 1 2 := by
  have he := ef_implements priceA700 false 1 2
  have hc := target_continuous priceA700 false 1 2
  exact safe_of_box (Box.vert
    (Box.horiz
      (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=2) (B:=2^224) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.radial (n:=1) (fx:=false) (fy:=true) (by decide) (by decide)
          (Radial.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=2) (fx:=false) (fy:=true) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=2) (fx:=false) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
    (Box.horiz
      (Box.checked (a:=1) (b:=2) (c:=0) (d:=1) (m:=2) (B:=2^224) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.checked (a:=1) (b:=2) (c:=1) (d:=2) (m:=2) (B:=2^224) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))

theorem safeA700P13 : Safe priceA700 false 1 3 := by
  have he := ef_implements priceA700 false 1 3
  have hc := target_continuous priceA700 false 1 3
  exact safe_of_box (Box.vert
    (Box.horiz
      (Box.radial (n:=8) (fx:=false) (fy:=false) (by decide) (by decide)
          (Radial.checked (a:=0) (b:=16) (c:=0) (d:=16) (m:=32) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=8) (n:=8) (B:=2^512) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.split (Radial.split (Radial.split (Radial.checked (a:=0) (b:=16) (c:=0) (d:=16) (m:=32) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=8) (B:=2^512) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=0) (b:=16) (c:=0) (d:=16) (m:=32) (fx:=false) (fy:=false) (swap:=true) (l:=1) (h:=2) (n:=8) (B:=2^512) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
            (Radial.checked (a:=0) (b:=16) (c:=0) (d:=16) (m:=32) (fx:=false) (fy:=false) (swap:=true) (l:=2) (h:=4) (n:=8) (B:=2^512) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
            (Radial.checked (a:=0) (b:=16) (c:=0) (d:=16) (m:=32) (fx:=false) (fy:=false) (swap:=true) (l:=4) (h:=8) (n:=8) (B:=2^512) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.checked (a:=0) (b:=4) (c:=16) (d:=20) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=0) (b:=4) (c:=20) (d:=24) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.horiz
              (Box.checked (a:=4) (b:=8) (c:=16) (d:=20) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=4) (b:=8) (c:=20) (d:=24) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.radial (n:=2) (fx:=false) (fy:=true) (by decide) (by decide)
              (Radial.checked (a:=0) (b:=8) (c:=24) (d:=32) (m:=32) (fx:=false) (fy:=true) (swap:=false) (l:=0) (h:=2) (n:=2) (B:=2^448) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
              (Radial.split (Radial.checked (a:=0) (b:=8) (c:=24) (d:=32) (m:=32) (fx:=false) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=2) (B:=2^448) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                (Radial.checked (a:=0) (b:=8) (c:=24) (d:=32) (m:=32) (fx:=false) (fy:=true) (swap:=true) (l:=1) (h:=2) (n:=2) (B:=2^448) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))
        (Box.horiz
          (Box.checked (a:=8) (b:=16) (c:=16) (d:=24) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.horiz
              (Box.checked (a:=8) (b:=12) (c:=24) (d:=28) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.vert
                (Box.horiz
                  (Box.checked (a:=8) (b:=10) (c:=28) (d:=30) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=8) (b:=10) (c:=30) (d:=32) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                (Box.horiz
                  (Box.checked (a:=10) (b:=12) (c:=28) (d:=30) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=10) (b:=12) (c:=30) (d:=32) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
            (Box.horiz
              (Box.checked (a:=12) (b:=16) (c:=24) (d:=28) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=12) (b:=16) (c:=28) (d:=32) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))
    (Box.horiz
      (Box.vert
        (Box.horiz
          (Box.checked (a:=16) (b:=24) (c:=0) (d:=8) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=16) (b:=24) (c:=8) (d:=16) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.vert
                (Box.horiz
                  (Box.checked (a:=24) (b:=26) (c:=0) (d:=2) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=24) (b:=26) (c:=2) (d:=4) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                (Box.horiz
                  (Box.checked (a:=26) (b:=28) (c:=0) (d:=2) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.vert
                    (Box.horiz
                      (Box.checked (a:=26) (b:=27) (c:=2) (d:=3) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                      (Box.checked (a:=26) (b:=27) (c:=3) (d:=4) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                    (Box.horiz
                      (Box.checked (a:=27) (b:=28) (c:=2) (d:=3) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                      (Box.checked (a:=27) (b:=28) (c:=3) (d:=4) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))
              (Box.checked (a:=24) (b:=28) (c:=4) (d:=8) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.horiz
              (Box.radial (n:=1) (fx:=true) (fy:=false) (by decide) (by decide)
                  (Radial.checked (a:=28) (b:=32) (c:=0) (d:=4) (m:=32) (fx:=true) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^448) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                  (Radial.checked (a:=28) (b:=32) (c:=0) (d:=4) (m:=32) (fx:=true) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^448) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
              (Box.checked (a:=28) (b:=32) (c:=4) (d:=8) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.vert
            (Box.horiz
              (Box.checked (a:=24) (b:=28) (c:=8) (d:=12) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=24) (b:=28) (c:=12) (d:=16) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.horiz
              (Box.checked (a:=28) (b:=32) (c:=8) (d:=12) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.vert
                (Box.horiz
                  (Box.checked (a:=28) (b:=30) (c:=12) (d:=14) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=28) (b:=30) (c:=14) (d:=16) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                (Box.horiz
                  (Box.checked (a:=30) (b:=32) (c:=12) (d:=14) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=30) (b:=32) (c:=14) (d:=16) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))))
      (Box.radial (n:=4) (fx:=true) (fy:=true) (by decide) (by decide)
          (Radial.checked (a:=16) (b:=32) (c:=16) (d:=32) (m:=32) (fx:=true) (fy:=true) (swap:=false) (l:=0) (h:=4) (n:=4) (B:=2^480) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.split (Radial.split (Radial.checked (a:=16) (b:=32) (c:=16) (d:=32) (m:=32) (fx:=true) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=4) (B:=2^480) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=16) (b:=32) (c:=16) (d:=32) (m:=32) (fx:=true) (fy:=true) (swap:=true) (l:=1) (h:=2) (n:=4) (B:=2^480) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
            (Radial.checked (a:=16) (b:=32) (c:=16) (d:=32) (m:=32) (fx:=true) (fy:=true) (swap:=true) (l:=2) (h:=4) (n:=4) (B:=2^480) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))))


end KuramotoCore.Round12.Hull

#print axioms KuramotoCore.Round12.Hull.safeA700P13
