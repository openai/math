module

public import OAI.NumberTheory.Langlands.GlobalAssembly.Split.Localize
public import OAI.NumberTheory.Langlands.GlobalReciprocity

/-!
# The split model satisfies Tate's axioms
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open GroupTheory.Langlands

open CFT WeilAtlas

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

variable [LocalFormation] [GlobalFormation] [LocalReciprocity]
  {T : Root} (S : Split T K)
  {F : Type} [Field F] [NumberField F] (i : ClosureHom ℚ F)

theorem Split.isArt : IsArtGlobal F (S.pin i).art := by
  intro v j hj x
  obtain ⟨l,h⟩ := S.localize i v j hj
  obtain ⟨y,rfl⟩ := LocalReciprocity.surjective_classArith _ x
  rw [← h.cl_apply y, LocalReciprocity.artLocal_classArith, TopAb.map_mk, ← h.gal]
  exact (S.pin i).art_cl _

theorem Split.art : (S.pin i).art = artGlobal F := IsArtGlobal.eq (S.isArt i)

theorem Split.tate : IsTate S.family where
  toIsWeilBase := S.base
  artGlobal_cl i x := by rw [← S.art i]; exact (S.pin i).art_cl x

end OAI.NumberTheory.Langlands.GlobalAssembly
