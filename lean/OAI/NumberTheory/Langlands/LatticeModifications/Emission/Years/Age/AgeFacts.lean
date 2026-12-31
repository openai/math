module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryAdjust
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryBerth
public import OAI.NumberTheory.Langlands.LatticeModifications.BankSafe

/-!
# Several age consequences
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Emission.Years.Age

open Supply PIT Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {x : Years K T} {U : UFrame I} {p : x.Buttons}
variable {d : Deck U} {s : ℕ → ℕ} {F : Face} {m : T.Records}
variable (a : x.Age U p s d F m)
include a

lemma aboard : Aboard (m.station U F) (x.lamp m) where
  toAdjusted := Theme.Records.adjusted a.decks
  furnished i := (a.lamp i).toFurnished
  bound := ⟨_,.of_forall fun i => (a.lamp i).unit.le⟩
  positive := a.bright
  full i := (a.lamp i).toFull

lemma floor : unitFloor (m.station U F) (x.lamp m) :=
  ⟨_,one_pos,.of_forall fun i => (a.lamp i).unit.ge⟩

lemma basic : (x.edict m U F).Basic := by
  apply Theme.Scenery.Valid.decree_basic a.scenery a.decks
  exact .of_forall (fun i =>
    ⟨{ id := fun _ => trivial
       assoc := fun _ _ _ => ⟨trivial,trivial⟩
       left := fun _ => ⟨trivial,trivial⟩
       right := fun _ => ⟨trivial,trivial⟩
       braid := fun _ _ => ⟨trivial,trivial⟩
       zero := fun _ _ _ => trivial
       add := fun _ _ => trivial
       smul := fun _ _ => trivial
       seq := fun _ _ _ => trivial
       whisk := fun _ _ => trivial },Guard.safeRank_any (x i).lamp.eye⟩)

end Emission.Years.Age

end OAI.NumberTheory.Langlands.LatticeModifications
