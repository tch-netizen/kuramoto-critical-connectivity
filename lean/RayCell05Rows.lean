import RayRowPackedCover
import RayCell05Profiles

namespace KuramotoCore.Round12.Rays.Cell05

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem scalar_bounds : RowCheck.Bounds raw 5 5 12 := by
  decide +kernel

theorem scalar_packed : ∀l a,RowCheck.packed raw 5 5 12 0 1 l a=true := by
  decide +kernel

theorem covers : SectorTrial.CoversRange (SectorTrial.atlas 5) (5/1000) (12/1000) :=
  RowCheck.packed_covers raw 5 5 12 0 1 (by decide) (by decide) (by decide)
    profiles scalar_bounds scalar_packed

end KuramotoCore.Round12.Rays.Cell05

#print axioms KuramotoCore.Round12.Rays.Cell05.scalar_bounds
#print axioms KuramotoCore.Round12.Rays.Cell05.scalar_packed
#print axioms KuramotoCore.Round12.Rays.Cell05.covers
