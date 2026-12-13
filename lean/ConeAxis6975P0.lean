import ConeAxis6975
import ConePairs

namespace KuramotoCore.Round12.Cone.ConeAxis6975
open Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 120000000

theorem safeP00 : Cone.Safe p false 0 0 := by
  have he := Cone.ef_implements p false 0 0
  have hc := Cone.target_continuous p false 0 0
  exact Cone.safe_of_box (Box.vert
    (Box.horiz
      (Box.checked (a:=0) (b:=2) (c:=0) (d:=2) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.vert
        (Box.checked (a:=0) (b:=1) (c:=2) (d:=4) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.checked (a:=1) (b:=2) (c:=2) (d:=4) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
    (Box.horiz
      (Box.vert
        (Box.checked (a:=2) (b:=3) (c:=0) (d:=2) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.checked (a:=3) (b:=4) (c:=0) (d:=2) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=2) (b:=4) (c:=2) (d:=4) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))

theorem safeP02 : Cone.Safe p false 0 2 := by
  have he := Cone.ef_implements p false 0 2
  have hc := Cone.target_continuous p false 0 2
  exact Cone.safe_of_box (Box.vert
    (Box.horiz
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.checked (a:=0) (b:=8) (c:=0) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=8) (b:=16) (c:=0) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=16) (c:=16) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=16) (b:=32) (c:=0) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.horiz
        (Box.checked (a:=0) (b:=32) (c:=32) (d:=48) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=0) (b:=16) (c:=48) (d:=56) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=16) (b:=32) (c:=48) (d:=56) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.vert
            (Box.vert
              (Box.horiz
                (Box.checked (a:=0) (b:=8) (c:=56) (d:=60) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.horiz
                    (Box.checked (a:=0) (b:=4) (c:=60) (d:=62) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.vert
                      (Box.checked (a:=0) (b:=2) (c:=62) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                      (Box.checked (a:=2) (b:=4) (c:=62) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
                  (Box.checked (a:=4) (b:=8) (c:=60) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
              (Box.horiz
                (Box.vert
                  (Box.checked (a:=8) (b:=12) (c:=56) (d:=60) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=12) (b:=16) (c:=56) (d:=60) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                (Box.checked (a:=8) (b:=16) (c:=60) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
            (Box.horiz
              (Box.horiz
                (Box.checked (a:=16) (b:=32) (c:=56) (d:=58) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.checked (a:=16) (b:=24) (c:=58) (d:=60) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=24) (b:=32) (c:=58) (d:=60) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
              (Box.checked (a:=16) (b:=32) (c:=60) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))
    (Box.horiz
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.vert
              (Box.horiz
                (Box.checked (a:=32) (b:=40) (c:=0) (d:=4) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=32) (b:=40) (c:=4) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.horiz
                (Box.checked (a:=40) (b:=48) (c:=0) (d:=4) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.horiz
                    (Box.vert
                      (Box.horiz
                        (Box.checked (a:=40) (b:=42) (c:=4) (d:=5) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                        (Box.checked (a:=40) (b:=42) (c:=5) (d:=6) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                      (Box.checked (a:=42) (b:=44) (c:=4) (d:=6) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                    (Box.checked (a:=40) (b:=44) (c:=6) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                  (Box.checked (a:=44) (b:=48) (c:=4) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
            (Box.checked (a:=48) (b:=64) (c:=0) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=32) (b:=64) (c:=8) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=32) (b:=64) (c:=16) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.horiz
        (Box.checked (a:=32) (b:=64) (c:=32) (d:=48) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=32) (b:=48) (c:=48) (d:=56) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=48) (b:=64) (c:=48) (d:=56) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.vert
            (Box.horiz
              (Box.checked (a:=32) (b:=48) (c:=56) (d:=60) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=32) (b:=48) (c:=60) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=48) (b:=64) (c:=56) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))

theorem safeP11 : Cone.Safe p false 1 1 := by
  have he := Cone.ef_implements p false 1 1
  have hc := Cone.target_continuous p false 1 1
  exact Cone.safe_of_box (Box.vert
    (Box.checked (a:=0) (b:=4) (c:=0) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
    (Box.horiz
      (Box.checked (a:=4) (b:=8) (c:=0) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.vert
        (Box.checked (a:=4) (b:=6) (c:=4) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=6) (b:=8) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.checked (a:=6) (b:=7) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=7) (b:=8) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))

theorem safeP13 : Cone.Safe p false 1 3 := by
  have he := Cone.ef_implements p false 1 3
  have hc := Cone.target_continuous p false 1 3
  exact Cone.safe_of_box (Box.horiz
    (Box.vert
      (Box.vert
        (Box.horiz
          (Box.horiz
            (Box.vert
              (Box.vert
                (Box.checked (a:=0) (b:=4) (c:=0) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=4) (b:=8) (c:=0) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=8) (b:=16) (c:=0) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=0) (b:=16) (c:=8) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.vert
            (Box.vert
              (Box.checked (a:=0) (b:=4) (c:=16) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=4) (b:=8) (c:=16) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=8) (b:=16) (c:=16) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.checked (a:=16) (b:=32) (c:=0) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.vert
        (Box.checked (a:=32) (b:=48) (c:=0) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.horiz
            (Box.checked (a:=48) (b:=64) (c:=0) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.horiz
              (Box.checked (a:=48) (b:=64) (c:=8) (d:=12) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.horiz
                (Box.checked (a:=48) (b:=64) (c:=12) (d:=14) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.checked (a:=48) (b:=56) (c:=14) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.vert
                    (Box.vert
                      (Box.checked (a:=56) (b:=58) (c:=14) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                      (Box.checked (a:=58) (b:=60) (c:=14) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                    (Box.checked (a:=60) (b:=64) (c:=14) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))
          (Box.vert
            (Box.checked (a:=48) (b:=56) (c:=16) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=56) (b:=64) (c:=16) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))
    (Box.vert
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.vert
              (Box.vert
                (Box.checked (a:=0) (b:=2) (c:=32) (d:=48) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.checked (a:=2) (b:=3) (c:=32) (d:=48) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.horiz
                    (Box.checked (a:=3) (b:=4) (c:=32) (d:=40) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=3) (b:=4) (c:=40) (d:=48) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
              (Box.checked (a:=4) (b:=8) (c:=32) (d:=48) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=8) (b:=16) (c:=32) (d:=48) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.vert
            (Box.vert
              (Box.horiz
                (Box.checked (a:=0) (b:=4) (c:=48) (d:=56) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.horiz
                    (Box.checked (a:=0) (b:=2) (c:=56) (d:=60) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.vert
                      (Box.checked (a:=0) (b:=1) (c:=60) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                      (Box.checked (a:=1) (b:=2) (c:=60) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
                  (Box.checked (a:=2) (b:=4) (c:=56) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
              (Box.checked (a:=4) (b:=8) (c:=48) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=8) (b:=16) (c:=48) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.checked (a:=16) (b:=32) (c:=32) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.horiz
        (Box.checked (a:=32) (b:=64) (c:=32) (d:=48) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=32) (b:=64) (c:=48) (d:=56) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.vert
              (Box.horiz
                (Box.checked (a:=32) (b:=40) (c:=56) (d:=60) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=32) (b:=40) (c:=60) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.horiz
                (Box.checked (a:=40) (b:=48) (c:=56) (d:=60) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=40) (b:=48) (c:=60) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
            (Box.checked (a:=48) (b:=64) (c:=56) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))

theorem safeP22 : Cone.Safe p false 2 2 := by
  have he := Cone.ef_implements p false 2 2
  have hc := Cone.target_continuous p false 2 2
  exact Cone.safe_of_box (Box.vert
    (Box.horiz
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.vert
                (Box.vert
                  (Box.horiz
                    (Box.horiz
                      (Box.vert
                        (Box.checked (a:=0) (b:=1) (c:=0) (d:=2) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                        (Box.checked (a:=1) (b:=2) (c:=0) (d:=2) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                      (Box.checked (a:=0) (b:=2) (c:=2) (d:=4) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                    (Box.checked (a:=0) (b:=2) (c:=4) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                  (Box.checked (a:=2) (b:=4) (c:=0) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                (Box.checked (a:=4) (b:=8) (c:=0) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=0) (b:=8) (c:=8) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=8) (b:=16) (c:=0) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=16) (c:=16) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=16) (b:=32) (c:=0) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=0) (b:=32) (c:=32) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.checked (a:=32) (b:=64) (c:=0) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))

theorem safeP33 : Cone.Safe p false 3 3 := by
  have he := Cone.ef_implements p false 3 3
  have hc := Cone.target_continuous p false 3 3
  exact Cone.safe_of_box (Box.vert
    (Box.vert
      (Box.vert
        (Box.horiz
          (Box.horiz
            (Box.checked (a:=0) (b:=1) (c:=0) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=0) (b:=1) (c:=2) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.horiz
            (Box.checked (a:=0) (b:=1) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=0) (b:=1) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.checked (a:=1) (b:=2) (c:=0) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=2) (b:=4) (c:=0) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.horiz
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.checked (a:=4) (b:=6) (c:=0) (d:=1) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=6) (b:=8) (c:=0) (d:=1) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=4) (b:=8) (c:=1) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=4) (b:=8) (c:=2) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=4) (b:=8) (c:=4) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))


end KuramotoCore.Round12.Cone.ConeAxis6975
