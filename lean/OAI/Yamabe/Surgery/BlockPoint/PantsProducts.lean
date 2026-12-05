module

public import OAI.Yamabe.Surgery.CornerCoordinates
public import OAI.Yamabe.Surgery.Pants.CollarData

/-!
Each raw block is the product of two extended pairs of pants, together with a label distinguishing
the two copies.
-/

namespace OAI

/-!
# Raw pants blocks

We describe the two pants-product blocks, before gluing. Use an ambient
open smooth manifold `BlockPoint` for local arguments and extend coordinate
charts past the boundary; restrict to the true closed blocks `BlockPoint.core`
for topological arguments including the quotient relation.

Reference coordinates are:

* `mk` globally on each block
* `firstMap` near a face from the first pair of pants; `secondMap` on
  the second
* `sectorMap` near an intersection of such faces.

The maps are totalized and accompanied by explicit coordinate getters.
Faces and their single-face strata are defined as images; see
`Yamabe.Surgery.BlockPoint.SmoothStructure` for properties.
-/

public section
noncomputable section

namespace Yamabe.Surgery

open Set Filter Topology

/-- Point in one of the (slightly extended) pants product blocks.
The tag is false for P012 × P345, true for P9ℓk × P867. -/
@[ext]
structure BlockPoint where
  block : Bool
  coordinates : Pants × Pants
deriving Inhabited

namespace BlockPoint

@[expose] def tagged : BlockPoint ≃ Bool × Pants × Pants where
  toFun z := (z.block, z.coordinates)
  invFun x := mk x.1 x.2
  left_inv _ := rfl
  right_inv _ := rfl

instance : TopologicalSpace BlockPoint :=
  TopologicalSpace.induced tagged inferInstance

@[expose] def homeomorph : BlockPoint ≃ₜ Bool × Pants × Pants :=
  tagged.toHomeomorphOfIsInducing ⟨rfl⟩

theorem homeomorph_apply (z : BlockPoint) : homeomorph z = (z.block, z.coordinates) := rfl

theorem homeomorph_symm_apply (x : Bool × Pants × Pants) :
    homeomorph.symm x = mk x.1 x.2 := rfl

instance : MeasurableSpace BlockPoint := borel _
instance : BorelSpace BlockPoint := ⟨rfl⟩

theorem continuous_block : Continuous block := homeomorph.continuous.fst

theorem continuous_coordinates : Continuous coordinates := homeomorph.continuous.snd

theorem continuous_mk (b : Bool) : Continuous (mk b) :=
  homeomorph.symm.continuous.comp (continuous_const.prodMk continuous_id)

theorem eventually_block (z : BlockPoint) : ∀ᶠ y in 𝓝 z, y.block = z.block :=
  continuous_block.continuousAt.eventually (show ∀ᶠ b in 𝓝 z.block, b = z.block by simp)

theorem isOpenMap_coordinates : IsOpenMap coordinates := isOpenMap_snd.comp homeomorph.isOpenMap

/-! ### Core -/

/-- The (pair of) closed blocks, inside ambient extensions. -/
@[expose] def core : Set BlockPoint := coordinates ⁻¹' (Pants.core ×ˢ Pants.core)

theorem mem_core {z : BlockPoint} :
    z ∈ core ↔ z.coordinates.1 ∈ Pants.core ∧ z.coordinates.2 ∈ Pants.core :=
  Iff.rfl

theorem mem_interior {z : BlockPoint} :
    z ∈ interior core ↔ z.coordinates.1 ∈ interior Pants.core ∧ z.coordinates.2 ∈ interior Pants.core := by
  rw [core, ← isOpenMap_coordinates.preimage_interior_eq_interior_preimage continuous_coordinates,
      interior_prod_eq]
  rfl

/-! ### Coordinate maps -/

@[expose] section

/-- Face coordinates (momentum/angle, transverse point), used while
the absolute momentum is below `Klein.width`. -/
abbrev CollarProduct := (ℝ × UnitAddCircle) × Pants

def firstMap (e : Seam) (x : CollarProduct) : BlockPoint :=
  mk e.block (Pants.cuff e.cuff x.1, x.2)

def firstGet (e : Seam) (z : BlockPoint) : CollarProduct :=
  (Pants.inverseCollar e.cuff z.coordinates.1, z.coordinates.2)

def secondMap (e : Seam) (x : CollarProduct) : BlockPoint :=
  mk e.block (x.2, Pants.cuff e.cuff x.1)

def secondGet (e : Seam) (z : BlockPoint) : CollarProduct :=
  (Pants.inverseCollar e.cuff z.coordinates.2, z.coordinates.1)

def sectorMap (s : Sector) (x : CornerCoord) : BlockPoint :=
  mk s.edge.block (Pants.cuff s.edge.cuff x.1, Pants.cuff s.cuff x.2)

def sectorGet (s : Sector) (z : BlockPoint) : CornerCoord :=
  (Pants.inverseCollar s.edge.cuff z.coordinates.1, Pants.inverseCollar s.cuff z.coordinates.2)

/-! ### Faces -/

def firstFace (e : Seam) : Set BlockPoint :=
  firstMap e '' {x | x.1.1 = 0 ∧ x.2 ∈ Pants.core}

def secondFace (e : Seam) : Set BlockPoint :=
  secondMap e '' {x | x.1.1 = 0 ∧ x.2 ∈ Pants.core}

def firstSingle (e : Seam) : Set BlockPoint :=
  firstMap e '' {x | x.1.1 = 0 ∧ x.2 ∈ interior Pants.core}

def secondSingle (e : Seam) : Set BlockPoint :=
  secondMap e '' {x | x.1.1 = 0 ∧ x.2 ∈ interior Pants.core}

end

theorem firstSingle_subset (e : Seam) : firstSingle e ⊆ firstFace e :=
  image_mono (fun _ h => ⟨h.1, interior_subset h.2⟩)

theorem secondSingle_subset (e : Seam) : secondSingle e ⊆ secondFace e :=
  image_mono (fun _ h => ⟨h.1, interior_subset h.2⟩)

theorem firstMap_mem_firstFace (e : Seam) {x : CollarProduct} (h₁ : x.1.1 = 0)
    (h₂ : x.2 ∈ Pants.core) :
    firstMap e x ∈ firstFace e :=
  ⟨x, ⟨h₁,h₂⟩, rfl⟩

theorem secondMap_mem_secondFace (e : Seam) {x : CollarProduct} (h₁ : x.1.1 = 0)
    (h₂ : x.2 ∈ Pants.core) :
    secondMap e x ∈ secondFace e :=
  ⟨x, ⟨h₁,h₂⟩, rfl⟩

theorem firstMap_mem_firstSingle (e : Seam) {x : CollarProduct} (h₁ : x.1.1 = 0)
    (h₂ : x.2 ∈ interior Pants.core) : firstMap e x ∈ firstSingle e :=
  ⟨x, ⟨h₁,h₂⟩, rfl⟩

theorem secondMap_mem_secondSingle (e : Seam) {x : CollarProduct} (h₁ : x.1.1 = 0)
    (h₂ : x.2 ∈ interior Pants.core) : secondMap e x ∈ secondSingle e :=
  ⟨x, ⟨h₁,h₂⟩, rfl⟩

end BlockPoint
end Yamabe.Surgery

end

end

end OAI
