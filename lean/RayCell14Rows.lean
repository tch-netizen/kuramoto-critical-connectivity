import RayRowPackedCover
import RayCell14Profiles

namespace KuramotoCore.Round12.Rays.Cell14

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem scalar_bounds : RowCheck.Bounds raw 0 40 70 := by
  decide +kernel

theorem scalar_packed : ∀l a,RowCheck.packed raw 0 40 70 0 1 l a=true := by
  decide +kernel

theorem covers : SectorTrial.CoversRange (SectorTrial.atlas 0) (40/1000) (70/1000) :=
  RowCheck.packed_covers raw 0 40 70 0 1 (by decide) (by decide) (by decide)
    profiles scalar_bounds scalar_packed

end KuramotoCore.Round12.Rays.Cell14

#print axioms KuramotoCore.Round12.Rays.Cell14.scalar_bounds
#print axioms KuramotoCore.Round12.Rays.Cell14.scalar_packed
#print axioms KuramotoCore.Round12.Rays.Cell14.covers
