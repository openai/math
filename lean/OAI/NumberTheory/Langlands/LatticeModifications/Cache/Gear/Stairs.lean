module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Bridge

/-! # Bridge growth -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}

lemma stairs {c : Config x} (v : c.Valid U) : x.Growth U c.A c.C where
  roles := .of_forall fun _ => Set.Subset.rfl
  region := .of_forall fun _ => le_sup_left
  common := by
    refine ⟨8,v.xok.mono ?_⟩
    intro i vi n
    obtain ⟨j,jm,jb⟩ := vi.rolesTest n
    exact ⟨j,⟨jm,jm⟩,jb⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
