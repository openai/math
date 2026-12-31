module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Space
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SitesSite

/-!
# Continuous coefficients on Display sites

FC:rec:internal defines [M]. Here the underlying presheaf.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

/-- Underlying map of spectra. -/
def locMap (f : X ⟶ Y) : C(X.base.space, Y.base.space) := spaceMap (baseMap f)

@[simp] theorem locMap_id (X : D.Test) : locMap (𝟙 X) = .id _ := by simp [locMap]

@[simp] theorem locMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    locMap (f ≫ g) = (locMap g).comp (locMap f) := by simp [locMap]

@[simp] theorem locMap_map (F : DisplayMap D E) (f : X ⟶ Y) :
    locMap (F.map f) = locMap f := by
  -- definally equal source and target
  unfold locMap
  rw [F.base_map]

/-- The continuous coefficient object [M], as a presheaf. -/
def bracket (D : Display k) (M : Type) [TopologicalSpace M] : D.Psh where
  obj X := ULift C(X.unop.base.space, M)
  map f := ↾fun g => ⟨g.down.comp (locMap f.unop)⟩
  map_id X := by
    ext
    simp
  map_comp f g := by
    ext
    simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
