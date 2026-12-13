import RayRowPackedCover
import RayCell19Profiles

namespace KuramotoCore.Round12.Rays.Cell19

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem scalar_bounds : RowCheck.Bounds raw 3 5 15 := by
  decide +kernel

theorem scalar_packed : ∀l a,RowCheck.packed raw 3 5 15 0 0 l a=true := by
  decide +kernel

theorem covers : SectorTrial.CoversRange (SectorTrial.atlas 3) (5/1000) (15/1000) :=
  RowCheck.packed_covers raw 3 5 15 0 0 (by decide) (by decide) (by decide)
    profiles scalar_bounds scalar_packed

end KuramotoCore.Round12.Rays.Cell19

#print axioms KuramotoCore.Round12.Rays.Cell19.scalar_bounds
#print axioms KuramotoCore.Round12.Rays.Cell19.scalar_packed
#print axioms KuramotoCore.Round12.Rays.Cell19.covers
