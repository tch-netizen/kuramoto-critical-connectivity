import RayRowPackedCover
import RayCell10Profiles

namespace KuramotoCore.Round12.Rays.Cell10

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem scalar_bounds : RowCheck.Bounds raw 1 40 100 := by
  decide +kernel

theorem scalar_packed : ∀l a,RowCheck.packed raw 1 40 100 0 0 l a=true := by
  decide +kernel

theorem covers : SectorTrial.CoversRange (SectorTrial.atlas 1) (40/1000) (100/1000) :=
  RowCheck.packed_covers raw 1 40 100 0 0 (by decide) (by decide) (by decide)
    profiles scalar_bounds scalar_packed

end KuramotoCore.Round12.Rays.Cell10

#print axioms KuramotoCore.Round12.Rays.Cell10.scalar_bounds
#print axioms KuramotoCore.Round12.Rays.Cell10.scalar_packed
#print axioms KuramotoCore.Round12.Rays.Cell10.covers
