import CurrentHard

noncomputable section
namespace KuramotoCore.Round12.Current
open Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 120000000

theorem hardK11 : Good hard true (0,true) (0,true) := by
  have he := implemented hard true (0,true) (0,true)
  have hc := cont hard true (0,true) (0,true)
  exact from_box (Box.vert
    (Box.horiz
      (Box.vert
        (Box.radial (n:=1) (fx:=false) (fy:=false) (by decide) (by decide)
            (Radial.checked (a:=0) (b:=2) (c:=0) (d:=4) (m:=8) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^768) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
            (Radial.checked (a:=0) (b:=2) (c:=0) (d:=4) (m:=8) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^768) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
        (Box.horiz
          (Box.checked (a:=2) (b:=4) (c:=0) (d:=2) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
          (Box.vert
            (Box.checked (a:=2) (b:=3) (c:=2) (d:=4) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=3) (b:=4) (c:=2) (d:=4) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
      (Box.checked (a:=0) (b:=4) (c:=4) (d:=8) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.horiz
      (Box.checked (a:=4) (b:=8) (c:=0) (d:=4) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.checked (a:=4) (b:=8) (c:=4) (d:=8) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))

theorem hardK12 : Good hard true (0,true) (1,false) := by
  have he := implemented hard true (0,true) (1,false)
  have hc := cont hard true (0,true) (1,false)
  exact from_box (Box.horiz
    (Box.vert
      (Box.radial (n:=1) (fx:=false) (fy:=false) (by decide) (by decide)
          (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=2) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^672) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
          (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=2) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^672) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
      (Box.checked (a:=1) (b:=2) (c:=0) (d:=1) (m:=2) (B:=2^640) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
    (Box.checked (a:=0) (b:=2) (c:=1) (d:=2) (m:=2) (B:=2^640) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))

theorem hardK13 : Good hard true (0,true) (1,true) := by
  have he := implemented hard true (0,true) (1,true)
  have hc := cont hard true (0,true) (1,true)
  exact from_box (Box.vert
    (Box.checked (a:=0) (b:=4) (c:=0) (d:=8) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
    (Box.vert
      (Box.horiz
        (Box.horiz
          (Box.vert
            (Box.checked (a:=4) (b:=5) (c:=0) (d:=2) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.checked (a:=5) (b:=6) (c:=0) (d:=2) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
          (Box.checked (a:=4) (b:=6) (c:=2) (d:=4) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
        (Box.checked (a:=4) (b:=6) (c:=4) (d:=8) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))
      (Box.checked (a:=6) (b:=8) (c:=0) (d:=8) (m:=8) (B:=2^736) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))

theorem hardK14 : Good hard true (0,true) (2,false) := by
  have he := implemented hard true (0,true) (2,false)
  have hc := cont hard true (0,true) (2,false)
  exact from_box (Box.vert
    (Box.checked (a:=0) (b:=32) (c:=0) (d:=64) (m:=64) (B:=2^896) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
    (Box.vert
      (Box.checked (a:=32) (b:=48) (c:=0) (d:=64) (m:=64) (B:=2^896) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
      (Box.vert
        (Box.checked (a:=48) (b:=56) (c:=0) (d:=64) (m:=64) (B:=2^896) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
        (Box.horiz
          (Box.vert
            (Box.checked (a:=56) (b:=60) (c:=0) (d:=32) (m:=64) (B:=2^896) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
            (Box.vert
              (Box.checked (a:=60) (b:=62) (c:=0) (d:=32) (m:=64) (B:=2^896) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
              (Box.horiz
                (Box.vert
                  (Box.checked (a:=62) (b:=63) (c:=0) (d:=16) (m:=64) (B:=2^896) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                  (Box.horiz
                    (Box.checked (a:=63) (b:=64) (c:=0) (d:=8) (m:=64) (B:=2^896) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))
                    (Box.checked (a:=63) (b:=64) (c:=8) (d:=16) (m:=64) (B:=2^896) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))
                (Box.checked (a:=62) (b:=64) (c:=16) (d:=32) (m:=64) (B:=2^896) (width:=25) (count:=625) he hc (by decide) (by decide +kernel)))))
          (Box.checked (a:=56) (b:=64) (c:=32) (d:=64) (m:=64) (B:=2^896) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))))))

theorem hardK15 : Good hard true (0,true) (2,true) := by
  have he := implemented hard true (0,true) (2,true)
  have hc := cont hard true (0,true) (2,true)
  exact from_box (Box.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (B:=2^608) (width:=25) (count:=625) he hc (by decide) (by decide +kernel))

theorem hardK16 : Good hard true (0,true) (3,false) := by
  have he := implemented hard true (0,true) (3,false)
  have hc := cont hard true (0,true) (3,false)
  exact from_box (Box.radial (n:=4) (fx:=false) (fy:=false) (by decide) (by decide)
      (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=2) (n:=4) (B:=2^672) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=2) (h:=4) (n:=4) (B:=2^672) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))
      (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=2) (n:=4) (B:=2^672) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.split (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=true) (l:=2) (h:=3) (n:=4) (B:=2^672) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
        (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=true) (l:=3) (h:=4) (n:=4) (B:=2^672) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))))

theorem hardK17 : Good hard true (0,true) (3,true) := by
  have he := implemented hard true (0,true) (3,true)
  have hc := cont hard true (0,true) (3,true)
  exact from_box (Box.radial (n:=1) (fx:=false) (fy:=false) (by decide) (by decide)
      (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=false) (l:=0) (h:=1) (n:=1) (B:=2^640) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
      (Radial.checked (a:=0) (b:=1) (c:=0) (d:=1) (m:=1) (fx:=false) (fy:=false) (swap:=true) (l:=0) (h:=1) (n:=1) (B:=2^640) (width:=49) (count:=1225) he hc (by decide) (by decide) (by decide) (by decide) (by decide +kernel)))


end KuramotoCore.Round12.Current
end
