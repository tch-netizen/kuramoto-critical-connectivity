import RayRowPackedCover
import RayCell04Profiles

namespace KuramotoCore.Round12.Rays.Cell04

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem scalar_bounds : RowCheck.Bounds raw 5 12 40 := by
  decide +kernel

theorem scalar_packed : ∀l a,RowCheck.packed raw 5 12 40 0 0 l a=true := by
  decide +kernel

theorem covers : SectorTrial.CoversRange (SectorTrial.atlas 5) (12/1000) (40/1000) :=
  RowCheck.packed_covers raw 5 12 40 0 0 (by decide) (by decide) (by decide)
    profiles scalar_bounds scalar_packed

end KuramotoCore.Round12.Rays.Cell04

#print axioms KuramotoCore.Round12.Rays.Cell04.scalar_bounds
#print axioms KuramotoCore.Round12.Rays.Cell04.scalar_packed
#print axioms KuramotoCore.Round12.Rays.Cell04.covers
