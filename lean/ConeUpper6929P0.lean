import ConeUpper6929
import ConePairs

namespace KuramotoCore.Round12.Cone.ConeUpper6929
open Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 120000000

theorem safeP00 : Cone.Safe p false 0 0 := by
  have he := Cone.ef_implements p false 0 0
  have hc := Cone.target_continuous p false 0 0
  exact Cone.safe_of_box (Box.vert
    (Box.checked (a:=0) (b:=1) (c:=0) (d:=2) (m:=2) (B:=2^272) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
    (Box.checked (a:=1) (b:=2) (c:=0) (d:=2) (m:=2) (B:=2^272) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))

theorem safeP02 : Cone.Safe p false 0 2 := by
  have he := Cone.ef_implements p false 0 2
  have hc := Cone.target_continuous p false 0 2
  exact Cone.safe_of_box (Box.horiz
    (Box.vert
      (Box.horiz
        (Box.horiz
          (Box.checked (a:=0) (b:=16) (c:=0) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=0) (b:=16) (c:=4) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=0) (b:=16) (c:=8) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.vert
        (Box.horiz
          (Box.horiz
            (Box.horiz
              (Box.checked (a:=16) (b:=24) (c:=0) (d:=2) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.vert
                (Box.checked (a:=16) (b:=20) (c:=2) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.horiz
                    (Box.checked (a:=20) (b:=22) (c:=2) (d:=3) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=20) (b:=22) (c:=3) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                  (Box.checked (a:=22) (b:=24) (c:=2) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
            (Box.checked (a:=16) (b:=24) (c:=4) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=16) (b:=24) (c:=8) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.checked (a:=24) (b:=32) (c:=0) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.checked (a:=24) (b:=28) (c:=8) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=28) (b:=32) (c:=8) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))
    (Box.vert
      (Box.horiz
        (Box.checked (a:=0) (b:=16) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.vert
            (Box.vert
              (Box.checked (a:=0) (b:=4) (c:=24) (d:=28) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=4) (b:=8) (c:=24) (d:=28) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=8) (b:=16) (c:=24) (d:=28) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.vert
            (Box.vert
              (Box.checked (a:=0) (b:=4) (c:=28) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=4) (b:=8) (c:=28) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=8) (b:=16) (c:=28) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
      (Box.vert
        (Box.checked (a:=16) (b:=24) (c:=16) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=24) (b:=28) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.vert
              (Box.checked (a:=28) (b:=30) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=30) (b:=32) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.checked (a:=24) (b:=32) (c:=24) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))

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
                      (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                      (Box.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                    (Box.checked (a:=0) (b:=1) (c:=2) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                  (Box.checked (a:=1) (b:=2) (c:=0) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                (Box.checked (a:=2) (b:=4) (c:=0) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=0) (b:=4) (c:=4) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=4) (b:=8) (c:=0) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=8) (c:=8) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=8) (b:=16) (c:=0) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=0) (b:=16) (c:=16) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.horiz
      (Box.checked (a:=16) (b:=32) (c:=0) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.vert
        (Box.checked (a:=16) (b:=24) (c:=16) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=24) (b:=32) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.checked (a:=24) (b:=28) (c:=24) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.horiz
              (Box.checked (a:=28) (b:=32) (c:=24) (d:=28) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.vert
                (Box.checked (a:=28) (b:=30) (c:=28) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=30) (b:=32) (c:=28) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))))

theorem safeP13 : Cone.Safe p false 1 3 := by
  have he := Cone.ef_implements p false 1 3
  have hc := Cone.target_continuous p false 1 3
  exact Cone.safe_of_box (Box.vert
    (Box.horiz
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.checked (a:=0) (b:=4) (c:=0) (d:=1) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=0) (b:=4) (c:=1) (d:=2) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=4) (b:=8) (c:=0) (d:=2) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=8) (c:=2) (d:=4) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=0) (b:=8) (c:=4) (d:=8) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.vert
        (Box.horiz
          (Box.checked (a:=0) (b:=4) (c:=8) (d:=12) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.horiz
            (Box.checked (a:=0) (b:=4) (c:=12) (d:=14) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.vert
              (Box.horiz
                (Box.checked (a:=0) (b:=2) (c:=14) (d:=15) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=0) (b:=2) (c:=15) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=2) (b:=4) (c:=14) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
        (Box.checked (a:=4) (b:=8) (c:=8) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
    (Box.checked (a:=8) (b:=16) (c:=0) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))

theorem safeP22 : Cone.Safe p false 2 2 := by
  have he := Cone.ef_implements p false 2 2
  have hc := Cone.target_continuous p false 2 2
  exact Cone.safe_of_box (Box.vert
    (Box.horiz
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=0) (b:=4) (c:=4) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=4) (b:=8) (c:=0) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=8) (c:=8) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=8) (b:=16) (c:=0) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=0) (b:=16) (c:=16) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.horiz
      (Box.checked (a:=16) (b:=32) (c:=0) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.vert
        (Box.checked (a:=16) (b:=24) (c:=16) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=24) (b:=32) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.checked (a:=24) (b:=28) (c:=24) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.horiz
              (Box.checked (a:=28) (b:=32) (c:=24) (d:=28) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.vert
                (Box.checked (a:=28) (b:=30) (c:=28) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.checked (a:=30) (b:=31) (c:=28) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=31) (b:=32) (c:=28) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))))))

theorem safeP33 : Cone.Safe p false 3 3 := by
  have he := Cone.ef_implements p false 3 3
  have hc := Cone.target_continuous p false 3 3
  exact Cone.safe_of_box (Box.vert
    (Box.vert
      (Box.vert
        (Box.horiz
          (Box.horiz
            (Box.checked (a:=0) (b:=2) (c:=0) (d:=4) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=0) (b:=2) (c:=4) (d:=8) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.horiz
            (Box.checked (a:=0) (b:=2) (c:=8) (d:=12) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.vert
              (Box.checked (a:=0) (b:=1) (c:=12) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=1) (b:=2) (c:=12) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
        (Box.checked (a:=2) (b:=4) (c:=0) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=4) (b:=8) (c:=0) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.horiz
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.checked (a:=8) (b:=12) (c:=0) (d:=2) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.horiz
              (Box.checked (a:=12) (b:=16) (c:=0) (d:=1) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=12) (b:=16) (c:=1) (d:=2) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.checked (a:=8) (b:=16) (c:=2) (d:=4) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=8) (b:=16) (c:=4) (d:=8) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=8) (b:=16) (c:=8) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))


end KuramotoCore.Round12.Cone.ConeUpper6929
