import CurrentHard

noncomputable section
namespace KuramotoCore.Round12.Current
open Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 120000000

theorem hardP22 : Good hard false (1,false) (1,false) := by
  have he := implemented hard false (1,false) (1,false)
  have hc := cont hard false (1,false) (1,false)
  exact from_box (Box.radial (n:=1) (fx:=false) (fy:=false) (by decide) (by decide)
      (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^640) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
      (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^640) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))

theorem hardP23 : Good hard false (1,false) (1,true) := by
  have he := implemented hard false (1,false) (1,true)
  have hc := cont hard false (1,false) (1,true)
  exact from_box (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (B:=2^608) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))

theorem hardP24 : Good hard false (1,false) (2,false) := by
  have he := implemented hard false (1,false) (2,false)
  have hc := cont hard false (1,false) (2,false)
  exact from_box (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (B:=2^608) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))

theorem hardP25 : Good hard false (1,false) (2,true) := by
  have he := implemented hard false (1,false) (2,true)
  have hc := cont hard false (1,false) (2,true)
  exact from_box (Box.radial (n:=8) (fx:=false) (fy:=false) (by decide) (by decide)
      (Radial.split (Radial.split (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=1) (h:=2) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=2) (h:=4) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=4) (h:=8) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
      (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=8) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))

theorem hardP26 : Good hard false (1,false) (3,false) := by
  have he := implemented hard false (1,false) (3,false)
  have hc := cont hard false (1,false) (3,false)
  exact from_box (Box.radial (n:=8) (fx:=false) (fy:=false) (by decide) (by decide)
      (Radial.split (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=2) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=2) (h:=3) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=3) (h:=4) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=4) (h:=8) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
      (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=8) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))

theorem hardP27 : Good hard false (1,false) (3,true) := by
  have he := implemented hard false (1,false) (3,true)
  have hc := cont hard false (1,false) (3,true)
  exact from_box (Box.radial (n:=1) (fx:=false) (fy:=false) (by decide) (by decide)
      (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^640) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
      (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^640) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))


end KuramotoCore.Round12.Current
end
