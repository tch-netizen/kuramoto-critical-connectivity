import HullPairs
import Hull6975Coeffs

namespace KuramotoCore.Round12.Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 180000000

theorem safeA6975P00 : Safe priceA6975 false 0 0 := by
  have he := ef_implements priceA6975 false 0 0
  have hc := target_continuous priceA6975 false 0 0
  exact safe_of_box (Box.vert
    (Box.vert
      (Box.vert
        (Box.horiz
          (Box.radial (n:=1) (fx:=false) (fy:=false) (by decide) (by decide)
              (Radial.checked (a:=0) (b:=1) (c:=0) (d:=4) (m:=8) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
              (Radial.checked (a:=0) (b:=1) (c:=0) (d:=4) (m:=8) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
          (Box.radial (n:=2) (fx:=false) (fy:=true) (by decide) (by decide)
              (Radial.split (Radial.checked (a:=0) (b:=1) (c:=4) (d:=8) (m:=8) (fx:=false) (fy:=true) (swap:=false) (l:=0) (h:=1) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                (Radial.checked (a:=0) (b:=1) (c:=4) (d:=8) (m:=8) (fx:=false) (fy:=true) (swap:=false) (l:=1) (h:=2) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
              (Radial.checked (a:=0) (b:=1) (c:=4) (d:=8) (m:=8) (fx:=false) (fy:=true) (swap:=true) (l:=0) (h:=2) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
        (Box.checked (a:=1) (b:=2) (c:=0) (d:=8) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=2) (b:=4) (c:=0) (d:=8) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.vert
      (Box.checked (a:=4) (b:=6) (c:=0) (d:=8) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.horiz
        (Box.radial (n:=2) (fx:=true) (fy:=false) (by decide) (by decide)
            (Radial.split (Radial.checked (a:=6) (b:=8) (c:=0) (d:=4) (m:=8) (fx:=true) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
              (Radial.checked (a:=6) (b:=8) (c:=0) (d:=4) (m:=8) (fx:=true) (fy:=false) (swap:=false) (l:=1) (h:=2) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
            (Radial.checked (a:=6) (b:=8) (c:=0) (d:=4) (m:=8) (fx:=true) (fy:=false) (swap:=true) (l:=0) (h:=2) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
        (Box.radial (n:=1) (fx:=true) (fy:=true) (by decide) (by decide)
            (Radial.checked (a:=6) (b:=8) (c:=4) (d:=8) (m:=8) (fx:=true) (fy:=true) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=6) (b:=8) (c:=4) (d:=8) (m:=8) (fx:=true) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))))

theorem safeA6975P01 : Safe priceA6975 false 0 1 := by
  have he := ef_implements priceA6975 false 0 1
  have hc := target_continuous priceA6975 false 0 1
  exact safe_of_box (Box.radial (n:=2) (fx:=false) (fy:=true) (by decide) (by decide)
      (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=true) (swap:=false) (l:=0) (h:=1) (n:=2) (B:=2^224) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=true) (swap:=false) (l:=1) (h:=2) (n:=2) (B:=2^224) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
      (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=true) (swap:=true) (l:=0) (h:=2) (n:=2) (B:=2^224) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))

theorem safeA6975P02 : Safe priceA6975 false 0 2 := by
  have he := ef_implements priceA6975 false 0 2
  have hc := target_continuous priceA6975 false 0 2
  exact safe_of_box (Box.horiz
    (Box.horiz
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.radial (n:=8) (fx:=false) (fy:=false) (by decide) (by decide)
                (Radial.split (Radial.checked (a:=0) (b:=32) (c:=0) (d:=4) (m:=64) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=4) (n:=8) (B:=2^544) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                  (Radial.split (Radial.split (Radial.checked (a:=0) (b:=32) (c:=0) (d:=4) (m:=64) (fx:=false) (fy:=false) (swap:=false) (l:=4) (h:=5) (n:=8) (B:=2^544) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                  (Radial.checked (a:=0) (b:=32) (c:=0) (d:=4) (m:=64) (fx:=false) (fy:=false) (swap:=false) (l:=5) (h:=6) (n:=8) (B:=2^544) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
                  (Radial.checked (a:=0) (b:=32) (c:=0) (d:=4) (m:=64) (fx:=false) (fy:=false) (swap:=false) (l:=6) (h:=8) (n:=8) (B:=2^544) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
                (Radial.checked (a:=0) (b:=32) (c:=0) (d:=4) (m:=64) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=8) (n:=8) (B:=2^544) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
            (Box.vert
              (Box.checked (a:=32) (b:=48) (c:=0) (d:=4) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.horiz
                (Box.radial (n:=2) (fx:=true) (fy:=false) (by decide) (by decide)
                    (Radial.checked (a:=48) (b:=64) (c:=0) (d:=2) (m:=64) (fx:=true) (fy:=false) (swap:=false) (l:=0) (h:=2) (n:=2) (B:=2^512) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                    (Radial.split (Radial.checked (a:=48) (b:=64) (c:=0) (d:=2) (m:=64) (fx:=true) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=2) (B:=2^512) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                      (Radial.checked (a:=48) (b:=64) (c:=0) (d:=2) (m:=64) (fx:=true) (fy:=false) (swap:=true) (l:=1) (h:=2) (n:=2) (B:=2^512) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
                (Box.vert
                  (Box.horiz
                    (Box.vert
                      (Box.checked (a:=48) (b:=52) (c:=2) (d:=3) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                      (Box.checked (a:=52) (b:=56) (c:=2) (d:=3) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                    (Box.checked (a:=48) (b:=56) (c:=3) (d:=4) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                  (Box.checked (a:=56) (b:=64) (c:=2) (d:=4) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))
          (Box.vert
            (Box.checked (a:=0) (b:=32) (c:=4) (d:=8) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=32) (b:=64) (c:=4) (d:=8) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.checked (a:=0) (b:=64) (c:=8) (d:=16) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.vert
              (Box.vert
                (Box.vert
                  (Box.vert
                    (Box.checked (a:=0) (b:=1) (c:=16) (d:=24) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=1) (b:=2) (c:=16) (d:=24) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                  (Box.checked (a:=2) (b:=4) (c:=16) (d:=24) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                (Box.checked (a:=4) (b:=8) (c:=16) (d:=24) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=8) (b:=16) (c:=16) (d:=24) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=16) (b:=32) (c:=16) (d:=24) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.vert
            (Box.vert
              (Box.vert
                (Box.checked (a:=0) (b:=4) (c:=24) (d:=32) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=4) (b:=8) (c:=24) (d:=32) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=8) (b:=16) (c:=24) (d:=32) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=16) (b:=32) (c:=24) (d:=32) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.checked (a:=32) (b:=64) (c:=16) (d:=32) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
    (Box.vert
      (Box.horiz
        (Box.checked (a:=0) (b:=32) (c:=32) (d:=48) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.vert
            (Box.vert
              (Box.checked (a:=0) (b:=8) (c:=48) (d:=56) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=8) (b:=16) (c:=48) (d:=56) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=16) (b:=32) (c:=48) (d:=56) (m:=64) (B:=2^448) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.radial (n:=32) (fx:=false) (fy:=true) (by decide) (by decide)
              (Radial.checked (a:=0) (b:=32) (c:=56) (d:=64) (m:=64) (fx:=false) (fy:=true) (swap:=false) (l:=0) (h:=32) (n:=32) (B:=2^608) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
              (Radial.split (Radial.split (Radial.split (Radial.checked (a:=0) (b:=32) (c:=56) (d:=64) (m:=64) (fx:=false) (fy:=true) (swap:=true) (l:=0) (h:=4) (n:=32) (B:=2^608) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                (Radial.split (Radial.split (Radial.checked (a:=0) (b:=32) (c:=56) (d:=64) (m:=64) (fx:=false) (fy:=true) (swap:=true) (l:=4) (h:=5) (n:=32) (B:=2^608) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                (Radial.checked (a:=0) (b:=32) (c:=56) (d:=64) (m:=64) (fx:=false) (fy:=true) (swap:=true) (l:=5) (h:=6) (n:=32) (B:=2^608) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
                (Radial.checked (a:=0) (b:=32) (c:=56) (d:=64) (m:=64) (fx:=false) (fy:=true) (swap:=true) (l:=6) (h:=8) (n:=32) (B:=2^608) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
                (Radial.checked (a:=0) (b:=32) (c:=56) (d:=64) (m:=64) (fx:=false) (fy:=true) (swap:=true) (l:=8) (h:=16) (n:=32) (B:=2^608) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
                (Radial.checked (a:=0) (b:=32) (c:=56) (d:=64) (m:=64) (fx:=false) (fy:=true) (swap:=true) (l:=16) (h:=32) (n:=32) (B:=2^608) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))))
      (Box.radial (n:=4) (fx:=true) (fy:=true) (by decide) (by decide)
          (Radial.split (Radial.split (Radial.checked (a:=32) (b:=64) (c:=32) (d:=64) (m:=64) (fx:=true) (fy:=true) (swap:=false) (l:=0) (h:=1) (n:=4) (B:=2^544) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=32) (b:=64) (c:=32) (d:=64) (m:=64) (fx:=true) (fy:=true) (swap:=false) (l:=1) (h:=2) (n:=4) (B:=2^544) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
            (Radial.checked (a:=32) (b:=64) (c:=32) (d:=64) (m:=64) (fx:=true) (fy:=true) (swap:=false) (l:=2) (h:=4) (n:=4) (B:=2^544) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
          (Radial.split (Radial.checked (a:=32) (b:=64) (c:=32) (d:=64) (m:=64) (fx:=true) (fy:=true) (swap:=true) (l:=0) (h:=2) (n:=4) (B:=2^544) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=32) (b:=64) (c:=32) (d:=64) (m:=64) (fx:=true) (fy:=true) (swap:=true) (l:=2) (h:=4) (n:=4) (B:=2^544) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))))

theorem safeA6975P03 : Safe priceA6975 false 0 3 := by
  have he := ef_implements priceA6975 false 0 3
  have hc := target_continuous priceA6975 false 0 3
  exact safe_of_box (Box.horiz
    (Box.vert
      (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=2) (B:=2^224) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.radial (n:=1) (fx:=true) (fy:=false) (by decide) (by decide)
          (Radial.checked (a:=1) (b:=2) (c:=0) (d:=1) (m:=2) (fx:=true) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=1) (b:=2) (c:=0) (d:=1) (m:=2) (fx:=true) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^256) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
    (Box.checked (a:=0) (b:=2) (c:=1) (d:=2) (m:=2) (B:=2^224) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))


end KuramotoCore.Round12.Hull

#print axioms KuramotoCore.Round12.Hull.safeA6975P03
