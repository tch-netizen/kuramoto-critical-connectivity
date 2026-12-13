import CurrentHard

noncomputable section
namespace KuramotoCore.Round12.Current
open Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 120000000

theorem hardK77 : Good hard true (3,true) (3,true) := by
  have he := implemented hard true (3,true) (3,true)
  have hc := cont hard true (3,true) (3,true)
  exact from_box (Box.vert
    (Box.horiz
      (Box.vert
        (Box.radial (n:=2) (fx:=false) (fy:=false) (by decide) (by decide)
            (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=2) (m:=4) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=2) (B:=2^736) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
              (Radial.checked (a:=0) (b:=1) (c:=0) (d:=2) (m:=4) (fx:=false) (fy:=false) (swap:=false) (l:=1) (h:=2) (n:=2) (B:=2^736) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
            (Radial.checked (a:=0) (b:=1) (c:=0) (d:=2) (m:=4) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=2) (n:=2) (B:=2^736) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
        (Box.checked (a:=1) (b:=2) (c:=0) (d:=2) (m:=4) (B:=2^704) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=0) (b:=2) (c:=2) (d:=4) (m:=4) (B:=2^704) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.checked (a:=2) (b:=4) (c:=0) (d:=4) (m:=4) (B:=2^704) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))


end KuramotoCore.Round12.Current
end
