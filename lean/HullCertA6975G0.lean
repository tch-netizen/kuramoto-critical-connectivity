import HullPairs
import Hull6975Coeffs

namespace KuramotoCore.Round12.Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 180000000

theorem safeA6975G00 : Safe priceA6975 true 0 0 := by
  have he := ef_implements priceA6975 true 0 0
  have hc := target_continuous priceA6975 true 0 0
  exact safe_of_box (Box.vert
    (Box.horiz
      (Box.radial (n:=2) (fx:=false) (fy:=false) (by decide) (by decide)
          (Radial.split (Radial.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=8) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=8) (fx:=false) (fy:=false) (swap:=false) (l:=1) (h:=2) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
          (Radial.split (Radial.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=8) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=8) (fx:=false) (fy:=false) (swap:=true) (l:=1) (h:=2) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.vert
              (Box.checked (a:=0) (b:=1) (c:=4) (d:=5) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=1) (b:=2) (c:=4) (d:=5) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=2) (b:=4) (c:=4) (d:=5) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.vert
            (Box.checked (a:=0) (b:=2) (c:=5) (d:=6) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=2) (b:=4) (c:=5) (d:=6) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=0) (b:=2) (c:=6) (d:=7) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=2) (b:=4) (c:=6) (d:=7) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.radial (n:=2) (fx:=false) (fy:=true) (by decide) (by decide)
              (Radial.checked (a:=0) (b:=4) (c:=7) (d:=8) (m:=8) (fx:=false) (fy:=true) (swap:=false) (l:=0) (h:=2) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
              (Radial.split (Radial.checked (a:=0) (b:=4) (c:=7) (d:=8) (m:=8) (fx:=false) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                (Radial.checked (a:=0) (b:=4) (c:=7) (d:=8) (m:=8) (fx:=false) (fy:=true) (swap:=true) (l:=1) (h:=2) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))))
    (Box.horiz
      (Box.vert
        (Box.horiz
          (Box.horiz
            (Box.checked (a:=4) (b:=6) (c:=0) (d:=1) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=4) (b:=6) (c:=1) (d:=2) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=4) (b:=6) (c:=2) (d:=4) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.radial (n:=1) (fx:=true) (fy:=false) (by decide) (by decide)
              (Radial.checked (a:=6) (b:=8) (c:=0) (d:=2) (m:=8) (fx:=true) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
              (Radial.checked (a:=6) (b:=8) (c:=0) (d:=2) (m:=8) (fx:=true) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
          (Box.checked (a:=6) (b:=8) (c:=2) (d:=4) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
      (Box.radial (n:=1) (fx:=true) (fy:=true) (by decide) (by decide)
          (Radial.checked (a:=4) (b:=8) (c:=4) (d:=8) (m:=8) (fx:=true) (fy:=true) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=4) (b:=8) (c:=4) (d:=8) (m:=8) (fx:=true) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))

theorem safeA6975G01 : Safe priceA6975 true 0 1 := by
  have he := ef_implements priceA6975 true 0 1
  have hc := target_continuous priceA6975 true 0 1
  exact safe_of_box (Box.horiz
    (Box.vert
      (Box.radial (n:=4) (fx:=false) (fy:=false) (by decide) (by decide)
          (Radial.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=8) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=4) (n:=4) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.split (Radial.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=8) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=2) (n:=4) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.split (Radial.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=8) (fx:=false) (fy:=false) (swap:=true) (l:=2) (h:=3) (n:=4) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=8) (fx:=false) (fy:=false) (swap:=true) (l:=3) (h:=4) (n:=4) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))
      (Box.horiz
        (Box.horiz
          (Box.radial (n:=2) (fx:=true) (fy:=false) (by decide) (by decide)
              (Radial.checked (a:=4) (b:=8) (c:=0) (d:=1) (m:=8) (fx:=true) (fy:=false) (swap:=false) (l:=0) (h:=2) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
              (Radial.split (Radial.checked (a:=4) (b:=8) (c:=0) (d:=1) (m:=8) (fx:=true) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                (Radial.checked (a:=4) (b:=8) (c:=0) (d:=1) (m:=8) (fx:=true) (fy:=false) (swap:=true) (l:=1) (h:=2) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
          (Box.checked (a:=4) (b:=8) (c:=1) (d:=2) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=4) (b:=8) (c:=2) (d:=4) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
    (Box.vert
      (Box.checked (a:=0) (b:=4) (c:=4) (d:=8) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.horiz
        (Box.checked (a:=4) (b:=8) (c:=4) (d:=6) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=4) (b:=8) (c:=6) (d:=7) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.checked (a:=4) (b:=6) (c:=7) (d:=8) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=6) (b:=8) (c:=7) (d:=8) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))

theorem safeA6975G02 : Safe priceA6975 true 0 2 := by
  have he := ef_implements priceA6975 true 0 2
  have hc := target_continuous priceA6975 true 0 2
  exact safe_of_box (Box.horiz
    (Box.horiz
      (Box.vert
        (Box.checked (a:=0) (b:=4) (c:=0) (d:=2) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=4) (b:=6) (c:=0) (d:=1) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.radial (n:=1) (fx:=true) (fy:=false) (by decide) (by decide)
                (Radial.checked (a:=6) (b:=8) (c:=0) (d:=1) (m:=8) (fx:=true) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                (Radial.checked (a:=6) (b:=8) (c:=0) (d:=1) (m:=8) (fx:=true) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
          (Box.checked (a:=4) (b:=8) (c:=1) (d:=2) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
      (Box.checked (a:=0) (b:=8) (c:=2) (d:=4) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.radial (n:=4) (fx:=false) (fy:=true) (by decide) (by decide)
        (Radial.checked (a:=0) (b:=8) (c:=4) (d:=8) (m:=8) (fx:=false) (fy:=true) (swap:=false) (l:=0) (h:=4) (n:=4) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.split (Radial.split (Radial.checked (a:=0) (b:=8) (c:=4) (d:=8) (m:=8) (fx:=false) (fy:=true) (swap:=true) (l:=0) (h:=1) (n:=4) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=0) (b:=8) (c:=4) (d:=8) (m:=8) (fx:=false) (fy:=true) (swap:=true) (l:=1) (h:=2) (n:=4) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
          (Radial.checked (a:=0) (b:=8) (c:=4) (d:=8) (m:=8) (fx:=false) (fy:=true) (swap:=true) (l:=2) (h:=4) (n:=4) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))

theorem safeA6975G03 : Safe priceA6975 true 0 3 := by
  have he := ef_implements priceA6975 true 0 3
  have hc := target_continuous priceA6975 true 0 3
  exact safe_of_box (Box.horiz
    (Box.vert
      (Box.vert
        (Box.horiz
          (Box.radial (n:=2) (fx:=false) (fy:=false) (by decide) (by decide)
              (Radial.split (Radial.checked (a:=0) (b:=2) (c:=0) (d:=2) (m:=8) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                (Radial.checked (a:=0) (b:=2) (c:=0) (d:=2) (m:=8) (fx:=false) (fy:=false) (swap:=false) (l:=1) (h:=2) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
              (Radial.checked (a:=0) (b:=2) (c:=0) (d:=2) (m:=8) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=2) (n:=2) (B:=2^352) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=2) (c:=2) (d:=4) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=2) (b:=4) (c:=0) (d:=4) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=4) (b:=8) (c:=0) (d:=4) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.vert
      (Box.horiz
        (Box.horiz
          (Box.checked (a:=0) (b:=4) (c:=4) (d:=5) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=0) (b:=4) (c:=5) (d:=6) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=0) (b:=4) (c:=6) (d:=8) (m:=8) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.radial (n:=4) (fx:=true) (fy:=true) (by decide) (by decide)
          (Radial.split (Radial.checked (a:=4) (b:=8) (c:=4) (d:=8) (m:=8) (fx:=true) (fy:=true) (swap:=false) (l:=0) (h:=2) (n:=4) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.split (Radial.checked (a:=4) (b:=8) (c:=4) (d:=8) (m:=8) (fx:=true) (fy:=true) (swap:=false) (l:=2) (h:=3) (n:=4) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=4) (b:=8) (c:=4) (d:=8) (m:=8) (fx:=true) (fy:=true) (swap:=false) (l:=3) (h:=4) (n:=4) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
          (Radial.split (Radial.checked (a:=4) (b:=8) (c:=4) (d:=8) (m:=8) (fx:=true) (fy:=true) (swap:=true) (l:=0) (h:=2) (n:=4) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=4) (b:=8) (c:=4) (d:=8) (m:=8) (fx:=true) (fy:=true) (swap:=true) (l:=2) (h:=4) (n:=4) (B:=2^384) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))))


end KuramotoCore.Round12.Hull

#print axioms KuramotoCore.Round12.Hull.safeA6975G03
