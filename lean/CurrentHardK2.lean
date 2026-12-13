import CurrentHard

noncomputable section
namespace KuramotoCore.Round12.Current
open Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 120000000

theorem hardK22 : Good hard true (1,false) (1,false) := by
  have he := implemented hard true (1,false) (1,false)
  have hc := cont hard true (1,false) (1,false)
  exact from_box (Box.vert
    (Box.radial (n:=2) (fx:=false) (fy:=false) (by decide) (by decide)
        (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=2) (m:=2) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=2) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=0) (b:=1) (c:=0) (d:=2) (m:=2) (fx:=false) (fy:=false) (swap:=false) (l:=1) (h:=2) (n:=2) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=2) (m:=2) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=2) (n:=2) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
    (Box.horiz
      (Box.checked (a:=1) (b:=2) (c:=0) (d:=1) (m:=2) (B:=2^640) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.checked (a:=1) (b:=2) (c:=1) (d:=2) (m:=2) (B:=2^640) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))

theorem hardK23 : Good hard true (1,false) (1,true) := by
  have he := implemented hard true (1,false) (1,true)
  have hc := cont hard true (1,false) (1,true)
  exact from_box (Box.vert
    (Box.vert
      (Box.radial (n:=4) (fx:=false) (fy:=false) (by decide) (by decide)
          (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=4) (m:=4) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=2) (n:=4) (B:=2^768) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=4) (m:=4) (fx:=false) (fy:=false) (swap:=false) (l:=2) (h:=3) (n:=4) (B:=2^768) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=0) (b:=1) (c:=0) (d:=4) (m:=4) (fx:=false) (fy:=false) (swap:=false) (l:=3) (h:=4) (n:=4) (B:=2^768) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))))
          (Radial.checked (a:=0) (b:=1) (c:=0) (d:=4) (m:=4) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=4) (n:=4) (B:=2^768) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
      (Box.horiz
        (Box.checked (a:=1) (b:=2) (c:=0) (d:=2) (m:=4) (B:=2^704) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=1) (b:=2) (c:=2) (d:=3) (m:=4) (B:=2^704) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.checked (a:=1) (b:=2) (c:=3) (d:=4) (m:=4) (B:=2^704) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
    (Box.checked (a:=2) (b:=4) (c:=0) (d:=4) (m:=4) (B:=2^704) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))

theorem hardK24 : Good hard true (1,false) (2,false) := by
  have he := implemented hard true (1,false) (2,false)
  have hc := cont hard true (1,false) (2,false)
  exact from_box (Box.radial (n:=8) (fx:=false) (fy:=false) (by decide) (by decide)
      (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=4) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=4) (h:=6) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=6) (h:=7) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=7) (h:=8) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))
      (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=8) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))

theorem hardK25 : Good hard true (1,false) (2,true) := by
  have he := implemented hard true (1,false) (2,true)
  have hc := cont hard true (1,false) (2,true)
  exact from_box (Box.radial (n:=8) (fx:=false) (fy:=false) (by decide) (by decide)
      (Radial.split (Radial.split (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=1) (h:=2) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=2) (h:=4) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=4) (h:=8) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
      (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=8) (n:=8) (B:=2^704) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))

theorem hardK26 : Good hard true (1,false) (3,false) := by
  have he := implemented hard true (1,false) (3,false)
  have hc := cont hard true (1,false) (3,false)
  exact from_box (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (B:=2^608) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))

theorem hardK27 : Good hard true (1,false) (3,true) := by
  have he := implemented hard true (1,false) (3,true)
  have hc := cont hard true (1,false) (3,true)
  exact from_box (Box.horiz
    (Box.vert
      (Box.checked (a:=0) (b:=8) (c:=0) (d:=8) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.vert
        (Box.checked (a:=8) (b:=12) (c:=0) (d:=8) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.horiz
            (Box.checked (a:=12) (b:=16) (c:=0) (d:=2) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=12) (b:=16) (c:=2) (d:=4) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=12) (b:=16) (c:=4) (d:=8) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
    (Box.horiz
      (Box.checked (a:=0) (b:=16) (c:=8) (d:=12) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.horiz
        (Box.checked (a:=0) (b:=16) (c:=12) (d:=14) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.checked (a:=0) (b:=16) (c:=14) (d:=15) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.vert
              (Box.checked (a:=0) (b:=4) (c:=15) (d:=16) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.checked (a:=4) (b:=8) (c:=15) (d:=16) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
            (Box.checked (a:=8) (b:=16) (c:=15) (d:=16) (m:=16) (B:=2^800) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))))


end KuramotoCore.Round12.Current
end
