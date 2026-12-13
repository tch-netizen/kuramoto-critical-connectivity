import HullPairs
import Hull6975Coeffs

namespace KuramotoCore.Round12.Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 180000000

theorem safeA6975G11 : Safe priceA6975 true 1 1 := by
  have he := ef_implements priceA6975 true 1 1
  have hc := target_continuous priceA6975 true 1 1
  exact safe_of_box (Box.vert
    (Box.vert
      (Box.horiz
        (Box.radial (n:=1) (fx:=false) (fy:=false) (by decide) (by decide)
            (Radial.checked (a:=0) (b:=2) (c:=0) (d:=4) (m:=8) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=0) (b:=2) (c:=0) (d:=4) (m:=8) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=0) (b:=1) (c:=4) (d:=6) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=1) (b:=2) (c:=4) (d:=6) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.radial (n:=8) (fx:=false) (fy:=true) (by decide) (by decide)
              (Radial.checked (a:=0) (b:=2) (c:=6) (d:=8) (m:=8) (fx:=false) (fy:=true) (swap:=false) (l:=0) (h:=8) (n:=8) (B:=2^416) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
              (Radial.split (Radial.split (Radial.split (Radial.checked (a:=0) (b:=2) (c:=6) (d:=8) (m:=8) (fx:=false) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=8) (B:=2^416) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                (Radial.checked (a:=0) (b:=2) (c:=6) (d:=8) (m:=8) (fx:=false) (fy:=true) (swap:=true) (l:=1) (h:=2) (n:=8) (B:=2^416) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
                (Radial.checked (a:=0) (b:=2) (c:=6) (d:=8) (m:=8) (fx:=false) (fy:=true) (swap:=true) (l:=2) (h:=4) (n:=8) (B:=2^416) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
                (Radial.checked (a:=0) (b:=2) (c:=6) (d:=8) (m:=8) (fx:=false) (fy:=true) (swap:=true) (l:=4) (h:=8) (n:=8) (B:=2^416) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))))
      (Box.checked (a:=2) (b:=4) (c:=0) (d:=8) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.horiz
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.checked (a:=4) (b:=6) (c:=0) (d:=1) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.radial (n:=4) (fx:=true) (fy:=false) (by decide) (by decide)
                (Radial.split (Radial.split (Radial.checked (a:=6) (b:=8) (c:=0) (d:=1) (m:=8) (fx:=true) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=4) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                  (Radial.checked (a:=6) (b:=8) (c:=0) (d:=1) (m:=8) (fx:=true) (fy:=false) (swap:=false) (l:=1) (h:=2) (n:=4) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
                  (Radial.checked (a:=6) (b:=8) (c:=0) (d:=1) (m:=8) (fx:=true) (fy:=false) (swap:=false) (l:=2) (h:=4) (n:=4) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
                (Radial.checked (a:=6) (b:=8) (c:=0) (d:=1) (m:=8) (fx:=true) (fy:=false) (swap:=true) (l:=0) (h:=4) (n:=4) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
          (Box.checked (a:=4) (b:=8) (c:=1) (d:=2) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=4) (b:=8) (c:=2) (d:=4) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.vert
        (Box.checked (a:=4) (b:=6) (c:=4) (d:=8) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=6) (b:=8) (c:=4) (d:=6) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.horiz
              (Box.checked (a:=6) (b:=7) (c:=6) (d:=7) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=6) (b:=7) (c:=7) (d:=8) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.radial (n:=2) (fx:=true) (fy:=true) (by decide) (by decide)
                (Radial.split (Radial.checked (a:=7) (b:=8) (c:=6) (d:=8) (m:=8) (fx:=true) (fy:=true) (swap:=false) (l:=0) (h:=1) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                  (Radial.checked (a:=7) (b:=8) (c:=6) (d:=8) (m:=8) (fx:=true) (fy:=true) (swap:=false) (l:=1) (h:=2) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
                (Radial.checked (a:=7) (b:=8) (c:=6) (d:=8) (m:=8) (fx:=true) (fy:=true) (swap:=true) (l:=0) (h:=2) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))))))

theorem safeA6975G12 : Safe priceA6975 true 1 2 := by
  have he := ef_implements priceA6975 true 1 2
  have hc := target_continuous priceA6975 true 1 2
  exact safe_of_box (Box.horiz
    (Box.vert
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.vert
                (Box.checked (a:=0) (b:=2) (c:=4) (d:=8) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.horiz
                    (Box.checked (a:=2) (b:=3) (c:=4) (d:=6) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=2) (b:=3) (c:=6) (d:=8) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                  (Box.checked (a:=3) (b:=4) (c:=4) (d:=8) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
            (Box.checked (a:=4) (b:=8) (c:=0) (d:=8) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.horiz
            (Box.checked (a:=0) (b:=8) (c:=8) (d:=12) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.horiz
              (Box.vert
                (Box.checked (a:=0) (b:=4) (c:=12) (d:=14) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=4) (b:=8) (c:=12) (d:=14) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=0) (b:=8) (c:=14) (d:=16) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
        (Box.horiz
          (Box.checked (a:=8) (b:=16) (c:=0) (d:=8) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.horiz
            (Box.checked (a:=8) (b:=16) (c:=8) (d:=12) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.vert
              (Box.horiz
                (Box.checked (a:=8) (b:=12) (c:=12) (d:=14) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=8) (b:=12) (c:=14) (d:=16) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=12) (b:=16) (c:=12) (d:=16) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))
      (Box.radial (n:=8) (fx:=true) (fy:=false) (by decide) (by decide)
          (Radial.split (Radial.split (Radial.split (Radial.checked (a:=16) (b:=32) (c:=0) (d:=16) (m:=32) (fx:=true) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=8) (B:=2^512) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=16) (b:=32) (c:=0) (d:=16) (m:=32) (fx:=true) (fy:=false) (swap:=false) (l:=1) (h:=2) (n:=8) (B:=2^512) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
            (Radial.checked (a:=16) (b:=32) (c:=0) (d:=16) (m:=32) (fx:=true) (fy:=false) (swap:=false) (l:=2) (h:=4) (n:=8) (B:=2^512) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
            (Radial.checked (a:=16) (b:=32) (c:=0) (d:=16) (m:=32) (fx:=true) (fy:=false) (swap:=false) (l:=4) (h:=8) (n:=8) (B:=2^512) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
          (Radial.split (Radial.split (Radial.checked (a:=16) (b:=32) (c:=0) (d:=16) (m:=32) (fx:=true) (fy:=false) (swap:=true) (l:=0) (h:=2) (n:=8) (B:=2^512) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=16) (b:=32) (c:=0) (d:=16) (m:=32) (fx:=true) (fy:=false) (swap:=true) (l:=2) (h:=4) (n:=8) (B:=2^512) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
            (Radial.checked (a:=16) (b:=32) (c:=0) (d:=16) (m:=32) (fx:=true) (fy:=false) (swap:=true) (l:=4) (h:=8) (n:=8) (B:=2^512) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))
    (Box.vert
      (Box.vert
        (Box.checked (a:=0) (b:=8) (c:=16) (d:=32) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.checked (a:=8) (b:=16) (c:=16) (d:=32) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.horiz
        (Box.checked (a:=16) (b:=32) (c:=16) (d:=24) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=16) (b:=24) (c:=24) (d:=28) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=24) (b:=32) (c:=24) (d:=28) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.vert
            (Box.checked (a:=16) (b:=24) (c:=28) (d:=32) (m:=32) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.radial (n:=2) (fx:=true) (fy:=true) (by decide) (by decide)
                (Radial.split (Radial.checked (a:=24) (b:=32) (c:=28) (d:=32) (m:=32) (fx:=true) (fy:=true) (swap:=false) (l:=0) (h:=1) (n:=2) (B:=2^448) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                  (Radial.checked (a:=24) (b:=32) (c:=28) (d:=32) (m:=32) (fx:=true) (fy:=true) (swap:=false) (l:=1) (h:=2) (n:=2) (B:=2^448) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
                (Radial.checked (a:=24) (b:=32) (c:=28) (d:=32) (m:=32) (fx:=true) (fy:=true) (swap:=true) (l:=0) (h:=2) (n:=2) (B:=2^448) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))))))

theorem safeA6975G13 : Safe priceA6975 true 1 3 := by
  have he := ef_implements priceA6975 true 1 3
  have hc := target_continuous priceA6975 true 1 3
  exact safe_of_box (Box.vert
    (Box.horiz
      (Box.checked (a:=0) (b:=2) (c:=0) (d:=2) (m:=4) (B:=2^256) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.radial (n:=2) (fx:=false) (fy:=true) (by decide) (by decide)
          (Radial.checked (a:=0) (b:=2) (c:=2) (d:=4) (m:=4) (fx:=false) (fy:=true) (swap:=false) (l:=0) (h:=2) (n:=2) (B:=2^320) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.split (Radial.checked (a:=0) (b:=2) (c:=2) (d:=4) (m:=4) (fx:=false) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=2) (B:=2^320) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=0) (b:=2) (c:=2) (d:=4) (m:=4) (fx:=false) (fy:=true) (swap:=true) (l:=1) (h:=2) (n:=2) (B:=2^320) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))
    (Box.horiz
      (Box.horiz
        (Box.radial (n:=1) (fx:=true) (fy:=false) (by decide) (by decide)
            (Radial.checked (a:=2) (b:=4) (c:=0) (d:=1) (m:=4) (fx:=true) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^288) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=2) (b:=4) (c:=0) (d:=1) (m:=4) (fx:=true) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^288) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
        (Box.checked (a:=2) (b:=4) (c:=1) (d:=2) (m:=4) (B:=2^256) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=2) (b:=4) (c:=2) (d:=4) (m:=4) (B:=2^256) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))


end KuramotoCore.Round12.Hull

#print axioms KuramotoCore.Round12.Hull.safeA6975G13
