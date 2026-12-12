module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.FromSP
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Lowest
public import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
import OAI.NumberTheory.Transcendence.Geo.Deligne.Density

/-! Weight step for compactification. -/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti Cell Geo

theorem FromSP.assemblyStep [Resolution] [Mixed] [Lowest] : FromSP := by
  intro X _ _ _ Y f i x
  obtain ⟨B,rfl,_⟩ := SnPair.compactify X
  have : ConnectedSpace B.bar.X := by
    rw [connectedSpace_iff_univ, ← B.j.hom.denseRange.closure_range]
    exact (isConnected_range B.j.hom.continuous).closure
  let s := algebraMap qbar ℂ
  obtain ⟨u,rfl⟩ := (singleB (Sp.pt s) ℂ i B.U).surjective x
  have mem :
      pullB (Sp.pt s) ℂ i (singleMap f) u ∈
        (LinearMap.range (pullB (Sp.pt s) ℂ i (singleMap B.j))).map
          (pullB (Sp.pt s) ℂ i (singleMap f)) := by
    rw [← Lowest.sn, map_W_pullB, projective_W_top _ _ _ le_rfl, inf_top_eq]
    exact ⟨_,rfl⟩
  obtain ⟨_, ⟨v,rfl⟩, h⟩ := mem
  refine ⟨⟨B.bar⟩, B.j, singleB (Sp.pt s) ℂ i _ v, ?_⟩
  simpa only [singleB_pullB] using congrArg (singleB _ _ _ Y.alg) h

end OAI.NumberTheory.Transcendence.MixedTate.Andre
