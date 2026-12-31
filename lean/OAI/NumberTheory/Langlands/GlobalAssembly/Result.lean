module

public import OAI.NumberTheory.Langlands.GlobalAssembly.Split.Tate
public import OAI.NumberTheory.Langlands.GlobalAssembly.Split.Recognition
public import OAI.NumberTheory.Langlands.GlobalAssembly.LocUnique

/-!
# The global Weil group
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open CFT WeilAtlas

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

variable [GlobalFormation] [LocalFormation] [LocalReciprocity]

theorem laws : GlobalWeilLaws := by
  obtain ⟨T⟩ := exists_atlas P Q
  obtain ⟨_,_,_,_,_,⟨S⟩⟩ := split_exists T
  exact .of_model S.tate

variable {X : ClassFamily K} (t : IsTate X)

include t in
/-- Any Tate model really is a split atlas. -/
theorem atlas : ∃ (T : Root) (S : Split T K), X = S.family := by
  obtain ⟨T⟩ := exists_atlas P Q
  obtain ⟨_,_,_,_,_,⟨U⟩⟩ := split_exists T
  exact ⟨T,U.transfer U.tate t⟩

include t in
theorem relative : RelativeLaws X := by
  obtain ⟨T,S,rfl⟩ := atlas t
  exact S.relative

include t in
theorem localize {F : Type} [Field F] [NumberField F]
    (i : ClosureHom ℚ F) (v : Place F) (j : ClosureHom F v.Comp)
    (hj : j.base = algebraMap F v.Comp) :
    ∃ l, X.IsLoc i v j l := by
  obtain ⟨T,S,rfl⟩ := atlas t
  exact S.localize i v j hj

theorem localization [GlobalWeilLaws] : WeilLocalization where
  exists_loc := localize GlobalWeilLaws.model
  conjugate := loc_unique GlobalWeilLaws.model.toIsWeilBase
  time_localization := loc_time GlobalWeilLaws.model.toIsWeilBase

end OAI.NumberTheory.Langlands.GlobalAssembly
