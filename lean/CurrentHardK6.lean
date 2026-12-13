import CurrentHard

noncomputable section
namespace KuramotoCore.Round12.Current
open Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 120000000

theorem hardK66 : Good hard true (3,false) (3,false) := by
  have he := implemented hard true (3,false) (3,false)
  have hc := cont hard true (3,false) (3,false)
  exact from_box (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (B:=2^608) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))

theorem hardK67 : Good hard true (3,false) (3,true) := by
  have he := implemented hard true (3,false) (3,true)
  have hc := cont hard true (3,false) (3,true)
  exact from_box (Box.vert
    (Box.horiz
      (Box.horiz
        (Box.horiz
          (Box.radial (n:=4) (fx:=false) (fy:=false) (by decide) (by decide)
              (Radial.checked (a:=0) (b:=8) (c:=0) (d:=2) (m:=16) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=4) (n:=4) (B:=2^864) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
              (Radial.split (Radial.checked (a:=0) (b:=8) (c:=0) (d:=2) (m:=16) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=2) (n:=4) (B:=2^864) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                (Radial.split (Radial.checked (a:=0) (b:=8) (c:=0) (d:=2) (m:=16) (fx:=false) (fy:=false) (swap:=true) (l:=2) (h:=3) (n:=4) (B:=2^864) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                (Radial.checked (a:=0) (b:=8) (c:=0) (d:=2) (m:=16) (fx:=false) (fy:=false) (swap:=true) (l:=3) (h:=4) (n:=4) (B:=2^864) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))
          (Box.checked (a:=0) (b:=8) (c:=2) (d:=4) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=0) (b:=8) (c:=4) (d:=8) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.horiz
        (Box.checked (a:=0) (b:=8) (c:=8) (d:=12) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=0) (b:=8) (c:=12) (d:=14) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.horiz
            (Box.checked (a:=0) (b:=8) (c:=14) (d:=15) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.vert
              (Box.vert
                (Box.checked (a:=0) (b:=2) (c:=15) (d:=16) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                (Box.checked (a:=2) (b:=4) (c:=15) (d:=16) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
              (Box.checked (a:=4) (b:=8) (c:=15) (d:=16) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))
    (Box.checked (a:=8) (b:=16) (c:=0) (d:=16) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))


end KuramotoCore.Round12.Current
end
