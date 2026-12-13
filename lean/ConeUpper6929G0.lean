import ConeUpper6929
import ConePairs

namespace KuramotoCore.Round12.Cone.ConeUpper6929
open Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 120000000

theorem safeG00 : Cone.Safe p true 0 0 := by
  have he := Cone.ef_implements p true 0 0
  have hc := Cone.target_continuous p true 0 0
  exact Cone.safe_of_box (Box.vert
    (Box.horiz
      (Box.vert
        (Box.checked (a:=0) (b:=2) (c:=0) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.checked (a:=2) (b:=4) (c:=0) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=0) (b:=4) (c:=4) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.horiz
      (Box.checked (a:=4) (b:=8) (c:=0) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.checked (a:=4) (b:=5) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=5) (b:=6) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=4) (b:=6) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.checked (a:=6) (b:=8) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=6) (b:=8) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))

theorem safeG02 : Cone.Safe p true 0 2 := by
  have he := Cone.ef_implements p true 0 2
  have hc := Cone.target_continuous p true 0 2
  exact Cone.safe_of_box (Box.horiz
    (Box.vert
      (Box.checked (a:=0) (b:=2) (c:=0) (d:=2) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.checked (a:=2) (b:=4) (c:=0) (d:=2) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.vert
      (Box.vert
        (Box.checked (a:=0) (b:=1) (c:=2) (d:=4) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.checked (a:=1) (b:=2) (c:=2) (d:=4) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=2) (b:=4) (c:=2) (d:=4) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))

theorem safeG11 : Cone.Safe p true 1 1 := by
  have he := Cone.ef_implements p true 1 1
  have hc := Cone.target_continuous p true 1 1
  exact Cone.safe_of_box (Box.vert
    (Box.vert
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.horiz
              (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=0) (b:=1) (c:=1) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=1) (b:=2) (c:=0) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=2) (c:=2) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.checked (a:=0) (b:=2) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.checked (a:=0) (b:=1) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=1) (b:=2) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
      (Box.checked (a:=2) (b:=4) (c:=0) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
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
          (Box.vert
            (Box.checked (a:=4) (b:=5) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=5) (b:=6) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=4) (b:=6) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=6) (b:=8) (c:=4) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))

theorem safeG13 : Cone.Safe p true 1 3 := by
  have he := Cone.ef_implements p true 1 3
  have hc := Cone.target_continuous p true 1 3
  exact Cone.safe_of_box (Box.horiz
    (Box.checked (a:=0) (b:=4) (c:=0) (d:=2) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
    (Box.vert
      (Box.vert
        (Box.horiz
          (Box.checked (a:=0) (b:=1) (c:=2) (d:=3) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=0) (b:=1) (c:=3) (d:=4) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=1) (b:=2) (c:=2) (d:=4) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=2) (b:=4) (c:=2) (d:=4) (m:=4) (B:=2^320) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))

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
          (Box.checked (a:=0) (b:=2) (c:=2) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=2) (b:=4) (c:=0) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=0) (b:=4) (c:=4) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.horiz
      (Box.checked (a:=4) (b:=8) (c:=0) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.vert
        (Box.checked (a:=4) (b:=6) (c:=4) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=6) (b:=8) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=6) (b:=8) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))

theorem safeG33 : Cone.Safe p true 3 3 := by
  have he := Cone.ef_implements p true 3 3
  have hc := Cone.target_continuous p true 3 3
  exact Cone.safe_of_box (Box.vert
    (Box.horiz
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.checked (a:=0) (b:=1) (c:=0) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=1) (b:=2) (c:=0) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=2) (c:=2) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=2) (b:=4) (c:=0) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.horiz
        (Box.checked (a:=0) (b:=4) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=0) (b:=4) (c:=6) (d:=7) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.checked (a:=0) (b:=2) (c:=7) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=2) (b:=4) (c:=7) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))
    (Box.horiz
      (Box.vert
        (Box.checked (a:=4) (b:=6) (c:=0) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=6) (b:=7) (c:=0) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=7) (b:=8) (c:=0) (d:=2) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=6) (b:=8) (c:=2) (d:=4) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
      (Box.vert
        (Box.horiz
          (Box.vert
            (Box.checked (a:=4) (b:=5) (c:=4) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.horiz
              (Box.checked (a:=5) (b:=6) (c:=4) (d:=5) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=5) (b:=6) (c:=5) (d:=6) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
          (Box.checked (a:=4) (b:=6) (c:=6) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=6) (b:=8) (c:=4) (d:=8) (m:=8) (B:=2^368) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))


end KuramotoCore.Round12.Cone.ConeUpper6929
