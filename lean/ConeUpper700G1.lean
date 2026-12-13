import ConeUpper700
import ConePairs

namespace KuramotoCore.Round12.Cone.ConeUpper700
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
              (Box.vert
                (Box.checked (a:=0) (b:=4) (c:=0) (d:=2) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=4) (b:=8) (c:=0) (d:=2) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=8) (b:=16) (c:=0) (d:=2) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.vert
              (Box.checked (a:=16) (b:=24) (c:=0) (d:=2) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.horiz
                (Box.checked (a:=24) (b:=32) (c:=0) (d:=1) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=24) (b:=32) (c:=1) (d:=2) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
          (Box.vert
            (Box.checked (a:=0) (b:=16) (c:=2) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=16) (b:=32) (c:=2) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.checked (a:=0) (b:=32) (c:=4) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=0) (b:=32) (c:=8) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.vert
      (Box.checked (a:=0) (b:=16) (c:=16) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.horiz
        (Box.checked (a:=16) (b:=32) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=16) (b:=32) (c:=24) (d:=28) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.horiz
            (Box.checked (a:=16) (b:=32) (c:=28) (d:=30) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.vert
              (Box.checked (a:=16) (b:=24) (c:=30) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=24) (b:=32) (c:=30) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))))

theorem safeG03 : Cone.Safe p true 0 3 := by
  have he := Cone.ef_implements p true 0 3
  have hc := Cone.target_continuous p true 0 3
  exact Cone.safe_of_box (Box.horiz
    (Box.vert
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.vert
              (Box.vert
                (Box.checked (a:=0) (b:=2) (c:=0) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=2) (b:=4) (c:=0) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=4) (b:=8) (c:=0) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=8) (b:=16) (c:=0) (d:=4) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=16) (c:=4) (d:=8) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=0) (b:=16) (c:=8) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=16) (b:=32) (c:=0) (d:=16) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.horiz
      (Box.vert
        (Box.checked (a:=0) (b:=16) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.checked (a:=16) (b:=32) (c:=16) (d:=24) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.checked (a:=0) (b:=8) (c:=24) (d:=28) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=8) (b:=16) (c:=24) (d:=28) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.vert
            (Box.checked (a:=0) (b:=8) (c:=28) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=8) (b:=16) (c:=28) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.horiz
          (Box.checked (a:=16) (b:=32) (c:=24) (d:=28) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.horiz
            (Box.checked (a:=16) (b:=32) (c:=28) (d:=30) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.horiz
              (Box.vert
                (Box.checked (a:=16) (b:=24) (c:=30) (d:=31) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=24) (b:=32) (c:=30) (d:=31) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=16) (b:=32) (c:=31) (d:=32) (m:=32) (B:=2^464) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))))

theorem safeG12 : Cone.Safe p true 1 2 := by
  have he := Cone.ef_implements p true 1 2
  have hc := Cone.target_continuous p true 1 2
  exact Cone.safe_of_box (Box.horiz
    (Box.vert
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.checked (a:=0) (b:=8) (c:=0) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.vert
                (Box.vert
                  (Box.checked (a:=0) (b:=2) (c:=8) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.horiz
                    (Box.vert
                      (Box.checked (a:=2) (b:=3) (c:=8) (d:=12) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                      (Box.checked (a:=3) (b:=4) (c:=8) (d:=12) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                    (Box.checked (a:=2) (b:=4) (c:=12) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
                (Box.vert
                  (Box.horiz
                    (Box.checked (a:=4) (b:=6) (c:=8) (d:=12) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=4) (b:=6) (c:=12) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                  (Box.checked (a:=6) (b:=8) (c:=8) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
            (Box.checked (a:=8) (b:=16) (c:=0) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=16) (c:=16) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=16) (b:=32) (c:=0) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.vert
              (Box.checked (a:=32) (b:=40) (c:=0) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.horiz
                (Box.checked (a:=40) (b:=48) (c:=0) (d:=4) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.horiz
                    (Box.checked (a:=40) (b:=44) (c:=4) (d:=6) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=40) (b:=44) (c:=6) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                  (Box.checked (a:=44) (b:=48) (c:=4) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
            (Box.checked (a:=48) (b:=64) (c:=0) (d:=8) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.vert
            (Box.checked (a:=32) (b:=48) (c:=8) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=48) (b:=64) (c:=8) (d:=16) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=32) (b:=48) (c:=16) (d:=24) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.horiz
              (Box.checked (a:=48) (b:=64) (c:=16) (d:=20) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.vert
                (Box.checked (a:=48) (b:=56) (c:=20) (d:=24) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.checked (a:=56) (b:=60) (c:=20) (d:=24) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=60) (b:=64) (c:=20) (d:=24) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))
          (Box.checked (a:=32) (b:=64) (c:=24) (d:=32) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
    (Box.horiz
      (Box.checked (a:=0) (b:=64) (c:=32) (d:=48) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.vert
        (Box.checked (a:=0) (b:=32) (c:=48) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=32) (b:=64) (c:=48) (d:=56) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.checked (a:=32) (b:=48) (c:=56) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.horiz
              (Box.checked (a:=48) (b:=64) (c:=56) (d:=60) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=48) (b:=64) (c:=60) (d:=64) (m:=64) (B:=2^512) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))))

theorem safeG23 : Cone.Safe p true 2 3 := by
  have he := Cone.ef_implements p true 2 3
  have hc := Cone.target_continuous p true 2 3
  exact Cone.safe_of_box (Box.horiz
    (Box.vert
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.vert
              (Box.vert
                (Box.vert
                  (Box.checked (a:=0) (b:=4) (c:=0) (d:=16) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.checked (a:=4) (b:=8) (c:=0) (d:=16) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                (Box.checked (a:=8) (b:=16) (c:=0) (d:=16) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=16) (b:=32) (c:=0) (d:=16) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.horiz
              (Box.vert
                (Box.vert
                  (Box.checked (a:=32) (b:=40) (c:=0) (d:=8) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.horiz
                    (Box.horiz
                      (Box.checked (a:=40) (b:=48) (c:=0) (d:=2) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                      (Box.vert
                        (Box.checked (a:=40) (b:=44) (c:=2) (d:=4) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                        (Box.horiz
                          (Box.vert
                            (Box.checked (a:=44) (b:=46) (c:=2) (d:=3) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                            (Box.checked (a:=46) (b:=48) (c:=2) (d:=3) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                          (Box.vert
                            (Box.checked (a:=44) (b:=46) (c:=3) (d:=4) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                            (Box.checked (a:=46) (b:=48) (c:=3) (d:=4) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))
                    (Box.checked (a:=40) (b:=48) (c:=4) (d:=8) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
                (Box.vert
                  (Box.horiz
                    (Box.checked (a:=48) (b:=56) (c:=0) (d:=4) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=48) (b:=56) (c:=4) (d:=8) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                  (Box.checked (a:=56) (b:=64) (c:=0) (d:=8) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
              (Box.checked (a:=32) (b:=64) (c:=8) (d:=16) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.vert
            (Box.checked (a:=0) (b:=32) (c:=16) (d:=32) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=32) (b:=64) (c:=16) (d:=32) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.checked (a:=0) (b:=64) (c:=32) (d:=64) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.horiz
        (Box.horiz
          (Box.checked (a:=64) (b:=128) (c:=0) (d:=16) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.horiz
            (Box.vert
              (Box.checked (a:=64) (b:=96) (c:=16) (d:=24) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.horiz
                (Box.checked (a:=96) (b:=128) (c:=16) (d:=20) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.vert
                    (Box.checked (a:=96) (b:=104) (c:=20) (d:=24) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=104) (b:=112) (c:=20) (d:=24) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
                  (Box.checked (a:=112) (b:=128) (c:=20) (d:=24) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
            (Box.checked (a:=64) (b:=128) (c:=24) (d:=32) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.checked (a:=64) (b:=128) (c:=32) (d:=64) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
    (Box.vert
      (Box.checked (a:=0) (b:=64) (c:=64) (d:=128) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.horiz
        (Box.checked (a:=64) (b:=128) (c:=64) (d:=96) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=64) (b:=128) (c:=96) (d:=112) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.horiz
              (Box.checked (a:=64) (b:=96) (c:=112) (d:=120) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=64) (b:=96) (c:=120) (d:=128) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.horiz
              (Box.checked (a:=96) (b:=128) (c:=112) (d:=120) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=96) (b:=128) (c:=120) (d:=128) (m:=128) (B:=2^560) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))))


end KuramotoCore.Round12.Cone.ConeUpper700
