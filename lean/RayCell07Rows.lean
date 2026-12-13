import RayRowPackedCover
import RayCell07Profiles

namespace KuramotoCore.Round12.Rays.Cell07

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem scalar_bounds : RowCheck.Bounds raw 6 5 40 := by
  decide +kernel

theorem scalar_packed : ∀l a,RowCheck.packed raw 6 5 40 0 0 l a=true := by
  decide +kernel

theorem covers : SectorTrial.CoversRange (SectorTrial.atlas 6) (5/1000) (40/1000) :=
  RowCheck.packed_covers raw 6 5 40 0 0 (by decide) (by decide) (by decide)
    profiles scalar_bounds scalar_packed

end KuramotoCore.Round12.Rays.Cell07

#print axioms KuramotoCore.Round12.Rays.Cell07.scalar_bounds
#print axioms KuramotoCore.Round12.Rays.Cell07.scalar_packed
#print axioms KuramotoCore.Round12.Rays.Cell07.covers
