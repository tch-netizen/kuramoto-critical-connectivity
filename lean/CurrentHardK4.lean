import CurrentHard

noncomputable section
namespace KuramotoCore.Round12.Current
open Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 120000000

theorem hardK44 : Good hard true (2,false) (2,false) := by
  have he := implemented hard true (2,false) (2,false)
  have hc := cont hard true (2,false) (2,false)
  exact from_box (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (B:=2^608) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))

theorem hardK45 : Good hard true (2,false) (2,true) := by
  have he := implemented hard true (2,false) (2,true)
  have hc := cont hard true (2,false) (2,true)
  exact from_box (Box.horiz
    (Box.horiz
      (Box.horiz
        (Box.horiz
          (Box.radial (n:=2) (fx:=false) (fy:=false) (by decide) (by decide)
              (Radial.checked (a:=0) (b:=16) (c:=0) (d:=1) (m:=16) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=2) (n:=2) (B:=2^832) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
              (Radial.split (Radial.checked (a:=0) (b:=16) (c:=0) (d:=1) (m:=16) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=2) (B:=2^832) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
                (Radial.checked (a:=0) (b:=16) (c:=0) (d:=1) (m:=16) (fx:=false) (fy:=false) (swap:=true) (l:=1) (h:=2) (n:=2) (B:=2^832) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
          (Box.vert
            (Box.checked (a:=0) (b:=8) (c:=1) (d:=2) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=8) (b:=16) (c:=1) (d:=2) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=0) (b:=8) (c:=2) (d:=3) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=8) (b:=16) (c:=2) (d:=3) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=0) (b:=16) (c:=3) (d:=4) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
      (Box.checked (a:=0) (b:=16) (c:=4) (d:=8) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.checked (a:=0) (b:=16) (c:=8) (d:=16) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))

theorem hardK46 : Good hard true (2,false) (3,false) := by
  have he := implemented hard true (2,false) (3,false)
  have hc := cont hard true (2,false) (3,false)
  exact from_box (Box.radial (n:=8) (fx:=false) (fy:=false) (by decide) (by decide)
      (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=4) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.split (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=4) (h:=5) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=5) (h:=6) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=6) (h:=8) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
      (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=8) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))

theorem hardK47 : Good hard true (2,false) (3,true) := by
  have he := implemented hard true (2,false) (3,true)
  have hc := cont hard true (2,false) (3,true)
  exact from_box (Box.radial (n:=4) (fx:=false) (fy:=false) (by decide) (by decide)
      (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=2) (n:=4) (B:=2^672) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=2) (h:=3) (n:=4) (B:=2^672) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=3) (h:=4) (n:=4) (B:=2^672) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
      (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=4) (n:=4) (B:=2^672) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))


end KuramotoCore.Round12.Current
end
