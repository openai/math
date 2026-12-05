module

public import OAI.Yamabe.Surgery.BlockAssembly
import OAI.Yamabe.Surgery.BlockPoint.Topology
import OAI.Yamabe.Manifolds.AtlasLocalCharts

namespace OAI

/-!
The two compact connected pieces of `blockManifold` meet in particular on the first
corner stratum (fan 0).
-/

set_option autoImplicit false

public section

namespace Yamabe.Surgery.EulerCharacteristic

open Set BlockPoint

@[instance] theorem before_connected : ConnectedSpace blockManifold := by
  let piece (b : Bool) := (blockMap ∘ mk b) '' (Pants.core ×ˢ Pants.core)
  have ok (b : Bool) : IsConnected (piece b) := by
    have pants := Pants.isPathConnected_core.isConnected
    apply (pants.prod pants).image
    intro x hx
    exact ((localDiffeomorphismAt_blockMap (x := mk b x) hx).continuousAt.comp
      (continuous_mk b).continuousAt).continuousWithinAt
  have touch (s : Sector) : blockMap (sectorMap s 0) ∈ piece s.edge.block :=
    ⟨_, firstFace_subset_core _ (sectorMap_onCore s (x := 0) ⟨rfl, rfl⟩).1, rfl⟩
  have all : piece false ∪ piece true = univ := eq_univ_of_forall fun x => by
    obtain ⟨⟨b, y⟩, hy, rfl⟩ := blockMap_surjective x
    cases b
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inr ⟨y, hy, rfl⟩
  rw [connectedSpace_iff_univ, ← all]
  let s : Sector := ⟨⟨false, 0⟩, 0⟩
  let t : Sector := ⟨⟨true, 0⟩, 1⟩
  refine IsConnected.union ⟨_, touch s, ?_⟩ (ok _) (ok _)
  rw [blockMap_sector_zero (show s.fan = t.fan from rfl)]
  exact touch t

end Yamabe.Surgery.EulerCharacteristic

end
end OAI
