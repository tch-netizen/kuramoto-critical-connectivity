import CurrentHard

noncomputable section
namespace KuramotoCore.Round12.Current
open Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 120000000

theorem hardK33 : Good hard true (1,true) (1,true) := by
  have he := implemented hard true (1,true) (1,true)
  have hc := cont hard true (1,true) (1,true)
  exact from_box (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (B:=2^608) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))

theorem hardK34 : Good hard true (1,true) (2,false) := by
  have he := implemented hard true (1,true) (2,false)
  have hc := cont hard true (1,true) (2,false)
  exact from_box (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (B:=2^608) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))

theorem hardK35 : Good hard true (1,true) (2,true) := by
  have he := implemented hard true (1,true) (2,true)
  have hc := cont hard true (1,true) (2,true)
  exact from_box (Box.horiz
    (Box.horiz
      (Box.vert
        (Box.horiz
          (Box.horiz
            (Box.radial (n:=1) (fx:=false) (fy:=false) (by decide) (by decide)
                (Radial.checked (a:=0) (b:=16) (c:=0) (d:=2) (m:=32) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^864) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                (Radial.checked (a:=0) (b:=16) (c:=0) (d:=2) (m:=32) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^864) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
            (Box.vert
              (Box.checked (a:=0) (b:=8) (c:=2) (d:=4) (m:=32) (B:=2^832) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.vert
                (Box.checked (a:=8) (b:=12) (c:=2) (d:=4) (m:=32) (B:=2^832) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.vert
                  (Box.checked (a:=12) (b:=14) (c:=2) (d:=4) (m:=32) (B:=2^832) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.horiz
                    (Box.checked (a:=14) (b:=16) (c:=2) (d:=3) (m:=32) (B:=2^832) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=14) (b:=16) (c:=3) (d:=4) (m:=32) (B:=2^832) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))
          (Box.checked (a:=0) (b:=16) (c:=4) (d:=8) (m:=32) (B:=2^832) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.checked (a:=16) (b:=32) (c:=0) (d:=4) (m:=32) (B:=2^832) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=16) (b:=32) (c:=4) (d:=8) (m:=32) (B:=2^832) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
      (Box.checked (a:=0) (b:=32) (c:=8) (d:=16) (m:=32) (B:=2^832) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.checked (a:=0) (b:=32) (c:=16) (d:=32) (m:=32) (B:=2^832) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))

theorem hardK36 : Good hard true (1,true) (3,false) := by
  have he := implemented hard true (1,true) (3,false)
  have hc := cont hard true (1,true) (3,false)
  exact from_box (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (B:=2^608) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))

theorem hardK37 : Good hard true (1,true) (3,true) := by
  have he := implemented hard true (1,true) (3,true)
  have hc := cont hard true (1,true) (3,true)
  exact from_box (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (B:=2^608) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))


end KuramotoCore.Round12.Current
end
