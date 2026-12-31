module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Patch

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


noncomputable section
variable {k : Type} [CommRing k] {D E : Display k}
variable {ι : Sort*}

theorem preimage_iSup {S T : Aff k} (f : S ⟶ T) (U : ι → affOpen T) :
    preimage f (⨆ i, U i) = ⨆ i, preimage f (U i) :=
  map_iSup (TopologicalSpace.Opens.comap (spaceMap f)) _

namespace Display.Patch

instance : SupSet D.Patch where
  sSup s := {
    on X := ⨆ I ∈ s, I.on X
    map f := by simp only [preimage_iSup, Patch.map] }

theorem lub (s : Set D.Patch) : IsLUB s (sSup s) :=
  ⟨fun I h _ => le_iSup₂_of_le I h le_rfl,
    fun _ h X => iSup₂_le fun _ hi => h hi X⟩

instance : CompleteLattice D.Patch where
  __ := (inferInstance : BoundedOrder D.Patch)
  __ := (inferInstance : DistribLattice D.Patch)
  __ := completeLatticeOfSup _ lub

theorem sSup_on (s : Set D.Patch) (X : D.Test) :
    (sSup s).on X = ⨆ I ∈ s, I.on X := rfl

@[simp] theorem iSup_on (I : ι → D.Patch) (X : D.Test) :
    (⨆ i, I i).on X = ⨆ i, (I i).on X := by
  change (sSup (Set.range I)).on X = _
  rw [sSup_on]
  exact iSup_range

theorem restrict_iSup (I : ι → E.Patch) (F : DisplayMap D E) :
    (⨆ i, I i).restrict F = ⨆ i, (I i).restrict F :=
  ext (fun X => by simp)

end Display.Patch

namespace Display.Eqn

instance : SupSet D.Eqn where
  sSup s := {
    on X := ⨆ I ∈ s, I.on X
    map f := by simp only [Ideal.map_iSup, Eqn.map] }

theorem lub (s : Set D.Eqn) : IsLUB s (sSup s) :=
  ⟨fun I h _ => le_iSup₂_of_le I h le_rfl,
    fun _ h X => iSup₂_le fun _ hi => h hi X⟩

instance : CompleteLattice D.Eqn where
  __ := (inferInstance : BoundedOrder D.Eqn)
  __ := (inferInstance : SemilatticeSup D.Eqn)
  __ := completeLatticeOfSup _ lub

theorem sSup_on (s : Set D.Eqn) (X : D.Test) :
    (sSup s).on X = ⨆ I ∈ s, I.on X := rfl

@[simp] theorem iSup_on (I : ι → D.Eqn) (X : D.Test) :
    (⨆ i, I i).on X = ⨆ i, (I i).on X := by
  change (sSup (Set.range I)).on X = _
  rw [sSup_on]
  exact iSup_range

theorem restrict_iSup (I : ι → E.Eqn) (F : DisplayMap D E) :
    (⨆ i, I i).restrict F = ⨆ i, (I i).restrict F :=
  ext (fun X => by simp)

end Display.Eqn

theorem affD_iSup {R : Type*} [CommRing R] (I : ι → Ideal R) :
    affD (⨆ i, I i) = ⨆ i, affD (I i) := by
  ext p
  change p ∈ affD _ ↔ p ∈ (⨆ i, affD (I i))
  simp [mem_affD]

theorem Display.Eqn.patch_iSup (I : ι → D.Eqn) :
    (⨆ i, I i).patch = ⨆ i, (I i).patch :=
  Display.Patch.ext fun _ => by simp [affD_iSup]

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
