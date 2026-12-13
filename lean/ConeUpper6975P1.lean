import ConeUpper6975
import ConePairs

namespace KuramotoCore.Round12.Cone.ConeUpper6975
open Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 120000000

theorem safeP01 : Cone.Safe p false 0 1 := by
  have he := Cone.ef_implements p false 0 1
  have hc := Cone.target_continuous p false 0 1
  exact Cone.safe_of_box (Box.horiz
    (Box.horiz
      (Box.horiz
        (Box.checked (a:=0) (b:=8) (c:=0) (d:=1) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.checked (a:=0) (b:=8) (c:=1) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=0) (b:=8) (c:=2) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.vert
      (Box.vert
        (Box.horiz
          (Box.checked (a:=0) (b:=2) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=0) (b:=2) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=2) (b:=4) (c:=4) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=4) (b:=8) (c:=4) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))

theorem safeP03 : Cone.Safe p false 0 3 := by
  have he := Cone.ef_implements p false 0 3
  have hc := Cone.target_continuous p false 0 3
  exact Cone.safe_of_box (Box.horiz
    (Box.vert
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.vert
              (Box.vert
                (Box.vert
                  (Box.vert
                    (Box.checked (a:=0) (b:=1) (c:=0) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=1) (b:=2) (c:=0) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                  (Box.checked (a:=2) (b:=4) (c:=0) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                (Box.checked (a:=4) (b:=8) (c:=0) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=8) (b:=16) (c:=0) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=16) (b:=32) (c:=0) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=32) (c:=8) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=0) (b:=32) (c:=16) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.checked (a:=32) (b:=48) (c:=0) (d:=4) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=32) (b:=48) (c:=4) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=48) (b:=64) (c:=0) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.vert
            (Box.checked (a:=32) (b:=48) (c:=8) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=48) (b:=64) (c:=8) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=32) (b:=48) (c:=16) (d:=24) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.vert
              (Box.checked (a:=48) (b:=56) (c:=16) (d:=24) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.vert
                (Box.checked (a:=56) (b:=60) (c:=16) (d:=24) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.checked (a:=60) (b:=62) (c:=16) (d:=24) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.vert
                    (Box.checked (a:=62) (b:=63) (c:=16) (d:=24) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=63) (b:=64) (c:=16) (d:=24) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))
          (Box.vert
            (Box.checked (a:=32) (b:=48) (c:=24) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.vert
              (Box.checked (a:=48) (b:=56) (c:=24) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.vert
                (Box.checked (a:=56) (b:=60) (c:=24) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=60) (b:=64) (c:=24) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))))
    (Box.horiz
      (Box.checked (a:=0) (b:=64) (c:=32) (d:=48) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.checked (a:=0) (b:=64) (c:=48) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))

theorem safeP12 : Cone.Safe p false 1 2 := by
  have he := Cone.ef_implements p false 1 2
  have hc := Cone.target_continuous p false 1 2
  exact Cone.safe_of_box (Box.vert
    (Box.horiz
      (Box.checked (a:=0) (b:=2) (c:=0) (d:=2) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.checked (a:=0) (b:=2) (c:=2) (d:=4) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.vert
      (Box.checked (a:=2) (b:=3) (c:=0) (d:=4) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.checked (a:=3) (b:=4) (c:=0) (d:=4) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))

theorem safeP23 : Cone.Safe p false 2 3 := by
  have he := Cone.ef_implements p false 2 3
  have hc := Cone.target_continuous p false 2 3
  exact Cone.safe_of_box (Box.horiz
    (Box.horiz
      (Box.horiz
        (Box.checked (a:=0) (b:=8) (c:=0) (d:=1) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.checked (a:=0) (b:=8) (c:=1) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=0) (b:=8) (c:=2) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.vert
      (Box.vert
        (Box.horiz
          (Box.checked (a:=0) (b:=2) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.checked (a:=0) (b:=1) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=1) (b:=2) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.checked (a:=2) (b:=4) (c:=4) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=4) (b:=8) (c:=4) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))


end KuramotoCore.Round12.Cone.ConeUpper6975
