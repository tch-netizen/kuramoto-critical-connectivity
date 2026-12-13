import ConeUpper700
import ConePairs

namespace KuramotoCore.Round12.Cone.ConeUpper700
open Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 120000000

theorem safeG00 : Cone.Safe p true 0 0 := by
  have he := Cone.ef_implements p true 0 0
  have hc := Cone.target_continuous p true 0 0
  exact Cone.safe_of_box (Box.vert
    (Box.horiz
      (Box.vert
        (Box.horiz
          (Box.checked (a:=0) (b:=2) (c:=0) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=0) (b:=2) (c:=2) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=2) (b:=4) (c:=0) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=0) (b:=4) (c:=4) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.horiz
      (Box.checked (a:=4) (b:=8) (c:=0) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.checked (a:=4) (b:=5) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.horiz
              (Box.checked (a:=5) (b:=6) (c:=4) (d:=5) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=5) (b:=6) (c:=5) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.checked (a:=4) (b:=6) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.checked (a:=6) (b:=8) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=6) (b:=8) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))

theorem safeG02 : Cone.Safe p true 0 2 := by
  have he := Cone.ef_implements p true 0 2
  have hc := Cone.target_continuous p true 0 2
  exact Cone.safe_of_box (Box.horiz
    (Box.horiz
      (Box.vert
        (Box.checked (a:=0) (b:=4) (c:=0) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=4) (b:=6) (c:=0) (d:=1) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=6) (b:=8) (c:=0) (d:=1) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=4) (b:=8) (c:=1) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
      (Box.checked (a:=0) (b:=8) (c:=2) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.vert
      (Box.vert
        (Box.checked (a:=0) (b:=2) (c:=4) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.checked (a:=2) (b:=4) (c:=4) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=4) (b:=8) (c:=4) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))

theorem safeG11 : Cone.Safe p true 1 1 := by
  have he := Cone.ef_implements p true 1 1
  have hc := Cone.target_continuous p true 1 1
  exact Cone.safe_of_box (Box.vert
    (Box.vert
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.vert
                (Box.checked (a:=0) (b:=2) (c:=0) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.horiz
                    (Box.checked (a:=2) (b:=3) (c:=0) (d:=2) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=2) (b:=3) (c:=2) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                  (Box.horiz
                    (Box.checked (a:=3) (b:=4) (c:=0) (d:=2) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=3) (b:=4) (c:=2) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
              (Box.checked (a:=0) (b:=4) (c:=4) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.horiz
              (Box.checked (a:=4) (b:=8) (c:=0) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=4) (b:=8) (c:=4) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.checked (a:=0) (b:=8) (c:=8) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.checked (a:=0) (b:=8) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.vert
              (Box.horiz
                (Box.checked (a:=0) (b:=2) (c:=24) (d:=28) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=0) (b:=2) (c:=28) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=2) (b:=4) (c:=24) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=4) (b:=8) (c:=24) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
      (Box.checked (a:=8) (b:=16) (c:=0) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.horiz
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.checked (a:=16) (b:=24) (c:=0) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.horiz
              (Box.vert
                (Box.checked (a:=24) (b:=28) (c:=0) (d:=2) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=28) (b:=32) (c:=0) (d:=2) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=24) (b:=32) (c:=2) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.checked (a:=16) (b:=32) (c:=4) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=16) (b:=32) (c:=8) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.checked (a:=16) (b:=20) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.horiz
              (Box.checked (a:=20) (b:=24) (c:=16) (d:=20) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.vert
                (Box.checked (a:=20) (b:=22) (c:=20) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.checked (a:=22) (b:=23) (c:=20) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=23) (b:=24) (c:=20) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))
          (Box.checked (a:=16) (b:=24) (c:=24) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.checked (a:=24) (b:=32) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=24) (b:=32) (c:=24) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))

theorem safeG13 : Cone.Safe p true 1 3 := by
  have he := Cone.ef_implements p true 1 3
  have hc := Cone.target_continuous p true 1 3
  exact Cone.safe_of_box (Box.vert
    (Box.horiz
      (Box.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.horiz
        (Box.checked (a:=0) (b:=4) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=0) (b:=4) (c:=6) (d:=7) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=0) (b:=4) (c:=7) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
    (Box.checked (a:=4) (b:=8) (c:=0) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))

theorem safeG22 : Cone.Safe p true 2 2 := by
  have he := Cone.ef_implements p true 2 2
  have hc := Cone.target_continuous p true 2 2
  exact Cone.safe_of_box (Box.vert
    (Box.horiz
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.horiz
              (Box.checked (a:=1) (b:=2) (c:=0) (d:=1) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=1) (b:=2) (c:=1) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.horiz
            (Box.checked (a:=0) (b:=2) (c:=2) (d:=3) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=0) (b:=2) (c:=3) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=2) (b:=3) (c:=0) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=3) (b:=4) (c:=0) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=2) (b:=4) (c:=2) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
      (Box.vert
        (Box.horiz
          (Box.checked (a:=0) (b:=2) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.checked (a:=0) (b:=1) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=1) (b:=2) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.checked (a:=2) (b:=4) (c:=4) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
    (Box.horiz
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.checked (a:=4) (b:=6) (c:=0) (d:=1) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=6) (b:=8) (c:=0) (d:=1) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=4) (b:=8) (c:=1) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=4) (b:=8) (c:=2) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.vert
        (Box.horiz
          (Box.checked (a:=4) (b:=6) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=4) (b:=6) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.checked (a:=6) (b:=8) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.checked (a:=6) (b:=7) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=7) (b:=8) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))

theorem safeG33 : Cone.Safe p true 3 3 := by
  have he := Cone.ef_implements p true 3 3
  have hc := Cone.target_continuous p true 3 3
  exact Cone.safe_of_box (Box.vert
    (Box.horiz
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.vert
                (Box.checked (a:=0) (b:=8) (c:=0) (d:=16) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=8) (b:=16) (c:=0) (d:=16) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=0) (b:=16) (c:=16) (d:=32) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=16) (b:=32) (c:=0) (d:=32) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=32) (c:=32) (d:=64) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=32) (b:=64) (c:=0) (d:=64) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.horiz
        (Box.checked (a:=0) (b:=64) (c:=64) (d:=96) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=0) (b:=64) (c:=96) (d:=112) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.vert
              (Box.checked (a:=0) (b:=16) (c:=112) (d:=128) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.horiz
                (Box.vert
                  (Box.checked (a:=16) (b:=24) (c:=112) (d:=120) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.horiz
                    (Box.checked (a:=24) (b:=32) (c:=112) (d:=116) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.horiz
                      (Box.checked (a:=24) (b:=32) (c:=116) (d:=118) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                      (Box.vert
                        (Box.checked (a:=24) (b:=28) (c:=118) (d:=120) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                        (Box.checked (a:=28) (b:=32) (c:=118) (d:=120) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))
                (Box.checked (a:=16) (b:=32) (c:=120) (d:=128) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
            (Box.checked (a:=32) (b:=64) (c:=112) (d:=128) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))
    (Box.horiz
      (Box.vert
        (Box.checked (a:=64) (b:=96) (c:=0) (d:=64) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=96) (b:=112) (c:=0) (d:=32) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.horiz
              (Box.checked (a:=112) (b:=128) (c:=0) (d:=16) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.vert
                (Box.vert
                  (Box.checked (a:=112) (b:=116) (c:=16) (d:=32) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.horiz
                    (Box.checked (a:=116) (b:=120) (c:=16) (d:=24) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.vert
                      (Box.checked (a:=116) (b:=118) (c:=24) (d:=32) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                      (Box.vert
                        (Box.checked (a:=118) (b:=119) (c:=24) (d:=32) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                        (Box.checked (a:=119) (b:=120) (c:=24) (d:=32) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))
                (Box.checked (a:=120) (b:=128) (c:=16) (d:=32) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
          (Box.checked (a:=96) (b:=128) (c:=32) (d:=64) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.checked (a:=64) (b:=80) (c:=64) (d:=80) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=64) (b:=80) (c:=80) (d:=96) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.horiz
              (Box.checked (a:=80) (b:=96) (c:=64) (d:=80) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.vert
                (Box.vert
                  (Box.checked (a:=80) (b:=84) (c:=80) (d:=96) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=84) (b:=88) (c:=80) (d:=96) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                (Box.checked (a:=88) (b:=96) (c:=80) (d:=96) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
          (Box.checked (a:=64) (b:=96) (c:=96) (d:=128) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=96) (b:=128) (c:=64) (d:=128) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))


end KuramotoCore.Round12.Cone.ConeUpper700
