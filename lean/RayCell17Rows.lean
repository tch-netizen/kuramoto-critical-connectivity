import RayRowPackedCover
import RayCell17Profiles

namespace KuramotoCore.Round12.Rays.Cell17

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem scalar_bounds : RowCheck.Bounds raw 3 40 100 := by
  decide +kernel

theorem scalar_packed : ∀l a,RowCheck.packed raw 3 40 100 0 0 l a=true := by
  decide +kernel

theorem covers : SectorTrial.CoversRange (SectorTrial.atlas 3) (40/1000) (100/1000) :=
  RowCheck.packed_covers raw 3 40 100 0 0 (by decide) (by decide) (by decide)
    profiles scalar_bounds scalar_packed

end KuramotoCore.Round12.Rays.Cell17

#print axioms KuramotoCore.Round12.Rays.Cell17.scalar_bounds
#print axioms KuramotoCore.Round12.Rays.Cell17.scalar_packed
#print axioms KuramotoCore.Round12.Rays.Cell17.covers
