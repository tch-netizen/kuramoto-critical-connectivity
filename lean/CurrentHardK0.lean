import CurrentHard

noncomputable section
namespace KuramotoCore.Round12.Current
open Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 120000000

theorem hardK00 : Good hard true (0,false) (0,false) := by
  have he := implemented hard true (0,false) (0,false)
  have hc := cont hard true (0,false) (0,false)
  exact from_box (Box.radial (n:=1) (fx:=false) (fy:=false) (by decide) (by decide)
      (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^640) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
      (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^640) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))

theorem hardK01 : Good hard true (0,false) (0,true) := by
  have he := implemented hard true (0,false) (0,true)
  have hc := cont hard true (0,false) (0,true)
  exact from_box (Box.radial (n:=8) (fx:=false) (fy:=false) (by decide) (by decide)
      (Radial.split (Radial.split (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=1) (h:=2) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=2) (h:=4) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=4) (h:=8) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
      (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=4) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=true) (l:=4) (h:=8) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))

theorem hardK02 : Good hard true (0,false) (1,false) := by
  have he := implemented hard true (0,false) (1,false)
  have hc := cont hard true (0,false) (1,false)
  exact from_box (Box.horiz
    (Box.checked (a:=0) (b:=8) (c:=0) (d:=4) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
    (Box.horiz
      (Box.vert
        (Box.horiz
          (Box.checked (a:=0) (b:=4) (c:=4) (d:=5) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=0) (b:=4) (c:=5) (d:=6) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=4) (b:=8) (c:=4) (d:=6) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=0) (b:=8) (c:=6) (d:=8) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))

theorem hardK03 : Good hard true (0,false) (1,true) := by
  have he := implemented hard true (0,false) (1,true)
  have hc := cont hard true (0,false) (1,true)
  exact from_box (Box.radial (n:=4) (fx:=false) (fy:=false) (by decide) (by decide)
      (Radial.split (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=4) (B:=2^672) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=1) (h:=2) (n:=4) (B:=2^672) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=2) (h:=4) (n:=4) (B:=2^672) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
      (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=2) (n:=4) (B:=2^672) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=true) (l:=2) (h:=4) (n:=4) (B:=2^672) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))

theorem hardK04 : Good hard true (0,false) (2,false) := by
  have he := implemented hard true (0,false) (2,false)
  have hc := cont hard true (0,false) (2,false)
  exact from_box (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (B:=2^608) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))

theorem hardK05 : Good hard true (0,false) (2,true) := by
  have he := implemented hard true (0,false) (2,true)
  have hc := cont hard true (0,false) (2,true)
  exact from_box (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (B:=2^608) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))

theorem hardK06 : Good hard true (0,false) (3,false) := by
  have he := implemented hard true (0,false) (3,false)
  have hc := cont hard true (0,false) (3,false)
  exact from_box (Box.radial (n:=1) (fx:=false) (fy:=false) (by decide) (by decide)
      (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^640) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
      (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^640) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))

theorem hardK07 : Good hard true (0,false) (3,true) := by
  have he := implemented hard true (0,false) (3,true)
  have hc := cont hard true (0,false) (3,true)
  exact from_box (Box.horiz
    (Box.vert
      (Box.checked (a:=0) (b:=4) (c:=0) (d:=4) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.vert
              (Box.checked (a:=4) (b:=5) (c:=0) (d:=1) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=5) (b:=6) (c:=0) (d:=1) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=6) (b:=8) (c:=0) (d:=1) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=4) (b:=8) (c:=1) (d:=2) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=4) (b:=8) (c:=2) (d:=4) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
    (Box.checked (a:=0) (b:=8) (c:=4) (d:=8) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))


end KuramotoCore.Round12.Current
end
