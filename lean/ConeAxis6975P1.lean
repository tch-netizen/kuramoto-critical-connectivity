import ConeAxis6975
import ConePairs

namespace KuramotoCore.Round12.Cone.ConeAxis6975
open Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 120000000

theorem safeP01 : Cone.Safe p false 0 1 := by
  have he := Cone.ef_implements p false 0 1
  have hc := Cone.target_continuous p false 0 1
  exact Cone.safe_of_box (Box.vert
    (Box.vert
      (Box.horiz
        (Box.horiz
          (Box.horiz
            (Box.checked (a:=0) (b:=2) (c:=0) (d:=1) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=0) (b:=2) (c:=1) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=2) (c:=2) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.checked (a:=0) (b:=2) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.horiz
              (Box.checked (a:=0) (b:=1) (c:=6) (d:=7) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=0) (b:=1) (c:=7) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=1) (b:=2) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
      (Box.checked (a:=2) (b:=4) (c:=0) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.checked (a:=4) (b:=8) (c:=0) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))

theorem safeP03 : Cone.Safe p false 0 3 := by
  have he := Cone.ef_implements p false 0 3
  have hc := Cone.target_continuous p false 0 3
  exact Cone.safe_of_box (Box.horiz
    (Box.horiz
      (Box.vert
        (Box.checked (a:=0) (b:=4) (c:=0) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=4) (b:=6) (c:=0) (d:=1) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.vert
              (Box.checked (a:=6) (b:=7) (c:=0) (d:=1) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=7) (b:=8) (c:=0) (d:=1) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.checked (a:=4) (b:=8) (c:=1) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
      (Box.checked (a:=0) (b:=8) (c:=2) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.checked (a:=0) (b:=8) (c:=4) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))

theorem safeP12 : Cone.Safe p false 1 2 := by
  have he := Cone.ef_implements p false 1 2
  have hc := Cone.target_continuous p false 1 2
  exact Cone.safe_of_box (Box.vert
    (Box.horiz
      (Box.checked (a:=0) (b:=8) (c:=0) (d:=8) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.vert
        (Box.horiz
          (Box.checked (a:=0) (b:=4) (c:=8) (d:=12) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=0) (b:=4) (c:=12) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=4) (b:=8) (c:=8) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
    (Box.horiz
      (Box.horiz
        (Box.horiz
          (Box.horiz
            (Box.checked (a:=8) (b:=16) (c:=0) (d:=1) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=8) (b:=16) (c:=1) (d:=2) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=8) (b:=16) (c:=2) (d:=4) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=8) (b:=16) (c:=4) (d:=8) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=8) (b:=16) (c:=8) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))

theorem safeP23 : Cone.Safe p false 2 3 := by
  have he := Cone.ef_implements p false 2 3
  have hc := Cone.target_continuous p false 2 3
  exact Cone.safe_of_box (Box.horiz
    (Box.checked (a:=0) (b:=16) (c:=0) (d:=8) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
    (Box.vert
      (Box.vert
        (Box.horiz
          (Box.checked (a:=0) (b:=4) (c:=8) (d:=12) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.vert
              (Box.checked (a:=0) (b:=1) (c:=12) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=1) (b:=2) (c:=12) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=2) (b:=4) (c:=12) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.checked (a:=4) (b:=8) (c:=8) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.vert
        (Box.checked (a:=8) (b:=12) (c:=8) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=12) (b:=16) (c:=8) (d:=12) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.checked (a:=12) (b:=14) (c:=12) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=14) (b:=16) (c:=12) (d:=16) (m:=16) (B:=2^416) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))


end KuramotoCore.Round12.Cone.ConeAxis6975
