import ConeAxis6929
import ConePairs

namespace KuramotoCore.Round12.Cone.ConeAxis6929
open Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 120000000

theorem safeP00 : Cone.Safe p false 0 0 := by
  have he := Cone.ef_implements p false 0 0
  have hc := Cone.target_continuous p false 0 0
  exact Cone.safe_of_box (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (B:=2^224) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))

theorem safeP02 : Cone.Safe p false 0 2 := by
  have he := Cone.ef_implements p false 0 2
  have hc := Cone.target_continuous p false 0 2
  exact Cone.safe_of_box (Box.vert
    (Box.horiz
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.checked (a:=0) (b:=4) (c:=0) (d:=2) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=4) (b:=8) (c:=0) (d:=2) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=8) (c:=2) (d:=4) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=0) (b:=8) (c:=4) (d:=8) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.horiz
        (Box.checked (a:=0) (b:=8) (c:=8) (d:=12) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=0) (b:=8) (c:=12) (d:=14) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.vert
              (Box.horiz
                (Box.checked (a:=0) (b:=2) (c:=14) (d:=15) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.checked (a:=0) (b:=1) (c:=15) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=1) (b:=2) (c:=15) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
              (Box.checked (a:=2) (b:=4) (c:=14) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.horiz
              (Box.vert
                (Box.checked (a:=4) (b:=6) (c:=14) (d:=15) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=6) (b:=8) (c:=14) (d:=15) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=4) (b:=8) (c:=15) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))
    (Box.horiz
      (Box.vert
        (Box.horiz
          (Box.horiz
            (Box.vert
              (Box.checked (a:=8) (b:=10) (c:=0) (d:=2) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=10) (b:=12) (c:=0) (d:=2) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.horiz
              (Box.vert
                (Box.vert
                  (Box.checked (a:=8) (b:=9) (c:=2) (d:=3) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=9) (b:=10) (c:=2) (d:=3) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                (Box.checked (a:=10) (b:=12) (c:=2) (d:=3) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=8) (b:=12) (c:=3) (d:=4) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.checked (a:=8) (b:=12) (c:=4) (d:=8) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=12) (b:=16) (c:=0) (d:=8) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.vert
        (Box.horiz
          (Box.checked (a:=8) (b:=12) (c:=8) (d:=12) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=8) (b:=12) (c:=12) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=12) (b:=14) (c:=8) (d:=12) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=14) (b:=16) (c:=8) (d:=12) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.vert
            (Box.checked (a:=12) (b:=14) (c:=12) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=14) (b:=16) (c:=12) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))

theorem safeP11 : Cone.Safe p false 1 1 := by
  have he := Cone.ef_implements p false 1 1
  have hc := Cone.target_continuous p false 1 1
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
                  (Box.horiz
                    (Box.checked (a:=2) (b:=4) (c:=0) (d:=4) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=2) (b:=4) (c:=4) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
                (Box.checked (a:=4) (b:=8) (c:=0) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=0) (b:=8) (c:=8) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=8) (b:=16) (c:=0) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=16) (c:=16) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=16) (b:=32) (c:=0) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=0) (b:=32) (c:=32) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.horiz
      (Box.checked (a:=32) (b:=64) (c:=0) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.vert
        (Box.checked (a:=32) (b:=48) (c:=32) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=48) (b:=64) (c:=32) (d:=48) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.checked (a:=48) (b:=56) (c:=48) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=56) (b:=64) (c:=48) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))

theorem safeP13 : Cone.Safe p false 1 3 := by
  have he := Cone.ef_implements p false 1 3
  have hc := Cone.target_continuous p false 1 3
  exact Cone.safe_of_box (Box.vert
    (Box.horiz
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.vert
                (Box.checked (a:=0) (b:=4) (c:=0) (d:=2) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=4) (b:=8) (c:=0) (d:=2) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=0) (b:=8) (c:=2) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=8) (b:=16) (c:=0) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=16) (c:=4) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.vert
            (Box.vert
              (Box.vert
                (Box.checked (a:=0) (b:=2) (c:=8) (d:=12) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=2) (b:=4) (c:=8) (d:=12) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=4) (b:=8) (c:=8) (d:=12) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=8) (b:=16) (c:=8) (d:=12) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.vert
            (Box.vert
              (Box.vert
                (Box.vert
                  (Box.checked (a:=0) (b:=1) (c:=12) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=1) (b:=2) (c:=12) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                (Box.checked (a:=2) (b:=4) (c:=12) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=4) (b:=8) (c:=12) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=8) (b:=16) (c:=12) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.vert
              (Box.vert
                (Box.checked (a:=0) (b:=1) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=1) (b:=2) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=2) (b:=4) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=4) (b:=8) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.vert
            (Box.vert
              (Box.horiz
                (Box.checked (a:=0) (b:=2) (c:=24) (d:=28) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.checked (a:=0) (b:=1) (c:=28) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=1) (b:=2) (c:=28) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
              (Box.checked (a:=2) (b:=4) (c:=24) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=4) (b:=8) (c:=24) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.checked (a:=8) (b:=16) (c:=16) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
    (Box.horiz
      (Box.checked (a:=16) (b:=32) (c:=0) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.vert
        (Box.checked (a:=16) (b:=24) (c:=16) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=24) (b:=32) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=24) (b:=32) (c:=24) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))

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
                    (Box.checked (a:=0) (b:=1) (c:=0) (d:=2) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=0) (b:=1) (c:=2) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                  (Box.checked (a:=1) (b:=2) (c:=0) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                (Box.checked (a:=2) (b:=4) (c:=0) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=0) (b:=4) (c:=4) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=4) (b:=8) (c:=0) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=8) (c:=8) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=8) (b:=16) (c:=0) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=0) (b:=16) (c:=16) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.checked (a:=16) (b:=32) (c:=0) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))

theorem safeP33 : Cone.Safe p false 3 3 := by
  have he := Cone.ef_implements p false 3 3
  have hc := Cone.target_continuous p false 3 3
  exact Cone.safe_of_box (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (B:=2^224) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))


end KuramotoCore.Round12.Cone.ConeAxis6929
