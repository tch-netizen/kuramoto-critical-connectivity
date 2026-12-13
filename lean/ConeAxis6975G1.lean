import ConeAxis6975
import ConePairs

namespace KuramotoCore.Round12.Cone.ConeAxis6975
open Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 120000000

theorem safeG01 : Cone.Safe p true 0 1 := by
  have he := Cone.ef_implements p true 0 1
  have hc := Cone.target_continuous p true 0 1
  exact Cone.safe_of_box (Box.horiz
    (Box.horiz
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.vert
              (Box.horiz
                (Box.checked (a:=0) (b:=8) (c:=0) (d:=1) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=0) (b:=8) (c:=1) (d:=2) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=8) (b:=16) (c:=0) (d:=2) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.vert
              (Box.checked (a:=16) (b:=24) (c:=0) (d:=2) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=24) (b:=32) (c:=0) (d:=2) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.vert
            (Box.checked (a:=0) (b:=16) (c:=2) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=16) (b:=32) (c:=2) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.checked (a:=0) (b:=32) (c:=4) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.vert
        (Box.checked (a:=0) (b:=16) (c:=8) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.checked (a:=16) (b:=32) (c:=8) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
    (Box.vert
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.checked (a:=0) (b:=8) (c:=16) (d:=20) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=8) (b:=16) (c:=16) (d:=20) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.vert
            (Box.checked (a:=0) (b:=8) (c:=20) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.vert
              (Box.checked (a:=8) (b:=12) (c:=20) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.vert
                (Box.checked (a:=12) (b:=14) (c:=20) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.horiz
                    (Box.checked (a:=14) (b:=15) (c:=20) (d:=22) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=14) (b:=15) (c:=22) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                  (Box.horiz
                    (Box.checked (a:=15) (b:=16) (c:=20) (d:=22) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.horiz
                      (Box.checked (a:=15) (b:=16) (c:=22) (d:=23) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                      (Box.checked (a:=15) (b:=16) (c:=23) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))))
        (Box.checked (a:=0) (b:=16) (c:=24) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.horiz
        (Box.horiz
          (Box.checked (a:=16) (b:=32) (c:=16) (d:=20) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.checked (a:=16) (b:=24) (c:=20) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=24) (b:=32) (c:=20) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.horiz
          (Box.vert
            (Box.vert
              (Box.checked (a:=16) (b:=20) (c:=24) (d:=28) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=20) (b:=24) (c:=24) (d:=28) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=24) (b:=32) (c:=24) (d:=28) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.vert
            (Box.checked (a:=16) (b:=24) (c:=28) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=24) (b:=32) (c:=28) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))

theorem safeG03 : Cone.Safe p true 0 3 := by
  have he := Cone.ef_implements p true 0 3
  have hc := Cone.target_continuous p true 0 3
  exact Cone.safe_of_box (Box.horiz
    (Box.vert
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.vert
              (Box.checked (a:=0) (b:=1) (c:=0) (d:=4) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=1) (b:=2) (c:=0) (d:=4) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=2) (b:=4) (c:=0) (d:=4) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=4) (c:=4) (d:=8) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=4) (b:=8) (c:=0) (d:=8) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=8) (b:=16) (c:=0) (d:=8) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.vert
      (Box.vert
        (Box.horiz
          (Box.checked (a:=0) (b:=4) (c:=8) (d:=12) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.horiz
              (Box.checked (a:=0) (b:=2) (c:=12) (d:=14) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=0) (b:=2) (c:=14) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=2) (b:=4) (c:=12) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.checked (a:=4) (b:=8) (c:=8) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.horiz
        (Box.checked (a:=8) (b:=16) (c:=8) (d:=12) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=8) (b:=16) (c:=12) (d:=14) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.checked (a:=8) (b:=12) (c:=14) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=12) (b:=16) (c:=14) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))

theorem safeG12 : Cone.Safe p true 1 2 := by
  have he := Cone.ef_implements p true 1 2
  have hc := Cone.target_continuous p true 1 2
  exact Cone.safe_of_box (Box.vert
    (Box.horiz
      (Box.horiz
        (Box.horiz
          (Box.horiz
            (Box.horiz
              (Box.checked (a:=0) (b:=32) (c:=0) (d:=2) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.vert
                (Box.checked (a:=0) (b:=16) (c:=2) (d:=4) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=16) (b:=32) (c:=2) (d:=4) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
            (Box.checked (a:=0) (b:=32) (c:=4) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=32) (c:=8) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.checked (a:=0) (b:=32) (c:=16) (d:=24) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.checked (a:=0) (b:=16) (c:=24) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=16) (b:=32) (c:=24) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.checked (a:=0) (b:=16) (c:=32) (d:=40) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.vert
              (Box.vert
                (Box.vert
                  (Box.horiz
                    (Box.vert
                      (Box.checked (a:=16) (b:=17) (c:=32) (d:=36) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                      (Box.checked (a:=17) (b:=18) (c:=32) (d:=36) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                    (Box.checked (a:=16) (b:=18) (c:=36) (d:=40) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                  (Box.horiz
                    (Box.checked (a:=18) (b:=20) (c:=32) (d:=36) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=18) (b:=20) (c:=36) (d:=40) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
                (Box.checked (a:=20) (b:=24) (c:=32) (d:=40) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=24) (b:=32) (c:=32) (d:=40) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.vert
            (Box.checked (a:=0) (b:=16) (c:=40) (d:=48) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=16) (b:=32) (c:=40) (d:=48) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.checked (a:=0) (b:=32) (c:=48) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
    (Box.horiz
      (Box.vert
        (Box.horiz
          (Box.horiz
            (Box.horiz
              (Box.checked (a:=32) (b:=48) (c:=0) (d:=4) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=32) (b:=48) (c:=4) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=32) (b:=48) (c:=8) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=32) (b:=48) (c:=16) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=48) (b:=56) (c:=0) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=56) (b:=64) (c:=0) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.vert
            (Box.checked (a:=48) (b:=56) (c:=16) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.vert
              (Box.checked (a:=56) (b:=60) (c:=16) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=60) (b:=64) (c:=16) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))
      (Box.vert
        (Box.checked (a:=32) (b:=48) (c:=32) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=48) (b:=56) (c:=32) (d:=48) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.vert
              (Box.checked (a:=56) (b:=60) (c:=32) (d:=48) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=60) (b:=64) (c:=32) (d:=48) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.checked (a:=48) (b:=64) (c:=48) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))

theorem safeG23 : Cone.Safe p true 2 3 := by
  have he := Cone.ef_implements p true 2 3
  have hc := Cone.target_continuous p true 2 3
  exact Cone.safe_of_box (Box.vert
    (Box.horiz
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=0) (b:=4) (c:=4) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=4) (b:=8) (c:=0) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.horiz
            (Box.checked (a:=0) (b:=8) (c:=8) (d:=12) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.vert
              (Box.checked (a:=0) (b:=4) (c:=12) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.vert
                (Box.checked (a:=4) (b:=6) (c:=12) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.checked (a:=6) (b:=7) (c:=12) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.horiz
                    (Box.checked (a:=7) (b:=8) (c:=12) (d:=14) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=7) (b:=8) (c:=14) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))))
        (Box.horiz
          (Box.checked (a:=8) (b:=16) (c:=0) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.horiz
              (Box.checked (a:=8) (b:=12) (c:=8) (d:=12) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.horiz
                (Box.checked (a:=8) (b:=12) (c:=12) (d:=14) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.horiz
                    (Box.vert
                      (Box.checked (a:=8) (b:=9) (c:=14) (d:=15) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                      (Box.checked (a:=9) (b:=10) (c:=14) (d:=15) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                    (Box.checked (a:=8) (b:=10) (c:=15) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                  (Box.checked (a:=10) (b:=12) (c:=14) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
            (Box.checked (a:=12) (b:=16) (c:=8) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
      (Box.vert
        (Box.checked (a:=0) (b:=8) (c:=16) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=8) (b:=12) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=12) (b:=16) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=8) (b:=16) (c:=24) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
    (Box.vert
      (Box.horiz
        (Box.checked (a:=16) (b:=24) (c:=0) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=16) (b:=24) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.horiz
            (Box.checked (a:=16) (b:=24) (c:=24) (d:=28) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.vert
              (Box.checked (a:=16) (b:=20) (c:=28) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=20) (b:=24) (c:=28) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))
      (Box.vert
        (Box.horiz
          (Box.checked (a:=24) (b:=28) (c:=0) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.horiz
            (Box.checked (a:=24) (b:=28) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=24) (b:=28) (c:=24) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.horiz
          (Box.checked (a:=28) (b:=32) (c:=0) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.checked (a:=28) (b:=30) (c:=16) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=30) (b:=32) (c:=16) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))


end KuramotoCore.Round12.Cone.ConeAxis6975
